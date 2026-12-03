import OMAStatements.S_oeis_a178527

namespace OMA.S_oeis_a178527

def ps0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]
def ss0 : List ℕ := [103]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ps0_sound : ∀ p ∈ ps0, Nat.Prime p := by
  norm_num [ps0]

def ps1 : List ℕ := [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
def ss1 : List ℕ := [107, 163, 167, 193, 197, 229, 233]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ps1_sound : ∀ p ∈ ps1, Nat.Prime p := by
  norm_num [ps1]

def ps2 : List ℕ := [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]
def ss2 : List ℕ := [257, 271, 283, 313, 317, 347, 359, 383, 397, 401]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ps2_sound : ∀ p ∈ ps2, Nat.Prime p := by
  norm_num [ps2]

def ps3 : List ℕ := [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593]
def ss3 : List ℕ := [431, 433, 457, 463, 467, 523, 557, 563, 587, 593]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ps3_sound : ∀ p ∈ ps3, Nat.Prime p := by
  norm_num [ps3]

def ps : List ℕ := ps0 ++ (ps1 ++ (ps2 ++ ps3))
def ss : List ℕ := ss0 ++ (ss1 ++ (ss2 ++ ss3))
def P : Finset ℕ := ⟨(ps : Multiset ℕ), by decide +kernel⟩
def S : Finset ℕ := ⟨(ss : Multiset ℕ), by decide +kernel⟩
def Q (n : ℕ) : Prop := 2 < (n-2).primeFactors.card ∨ 2 < (n+2).primeFactors.card
instance (n : ℕ) : Decidable (Q n) := by unfold Q;infer_instance
lemma P_sound : ∀ n ∈ P, Nat.Prime n := by
  change ∀ n ∈ ps, Nat.Prime n
  simp only [ps,List.forall_mem_append]
  exact ⟨ps0_sound,ps1_sound,ps2_sound,ps3_sound⟩
lemma P_bound : ∀ n ∈ P, n < 594 := by decide +kernel

def smallFactor (n : ℕ) : ℕ := #[0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0].getD n 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_0 : ∀ k ∈ List.range 24, (0+k) ∈ P ∨ (0+k) < 2 ∨
    (2 ≤ smallFactor (0+k) ∧ smallFactor (0+k) < (0+k) ∧ (0+k) % smallFactor (0+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_1 : ∀ k ∈ List.range 24, (24+k) ∈ P ∨ (24+k) < 2 ∨
    (2 ≤ smallFactor (24+k) ∧ smallFactor (24+k) < (24+k) ∧ (24+k) % smallFactor (24+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_2 : ∀ k ∈ List.range 24, (48+k) ∈ P ∨ (48+k) < 2 ∨
    (2 ≤ smallFactor (48+k) ∧ smallFactor (48+k) < (48+k) ∧ (48+k) % smallFactor (48+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_3 : ∀ k ∈ List.range 24, (72+k) ∈ P ∨ (72+k) < 2 ∨
    (2 ≤ smallFactor (72+k) ∧ smallFactor (72+k) < (72+k) ∧ (72+k) % smallFactor (72+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_4 : ∀ k ∈ List.range 24, (96+k) ∈ P ∨ (96+k) < 2 ∨
    (2 ≤ smallFactor (96+k) ∧ smallFactor (96+k) < (96+k) ∧ (96+k) % smallFactor (96+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_5 : ∀ k ∈ List.range 24, (120+k) ∈ P ∨ (120+k) < 2 ∨
    (2 ≤ smallFactor (120+k) ∧ smallFactor (120+k) < (120+k) ∧ (120+k) % smallFactor (120+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_6 : ∀ k ∈ List.range 24, (144+k) ∈ P ∨ (144+k) < 2 ∨
    (2 ≤ smallFactor (144+k) ∧ smallFactor (144+k) < (144+k) ∧ (144+k) % smallFactor (144+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_7 : ∀ k ∈ List.range 24, (168+k) ∈ P ∨ (168+k) < 2 ∨
    (2 ≤ smallFactor (168+k) ∧ smallFactor (168+k) < (168+k) ∧ (168+k) % smallFactor (168+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_8 : ∀ k ∈ List.range 24, (192+k) ∈ P ∨ (192+k) < 2 ∨
    (2 ≤ smallFactor (192+k) ∧ smallFactor (192+k) < (192+k) ∧ (192+k) % smallFactor (192+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_9 : ∀ k ∈ List.range 24, (216+k) ∈ P ∨ (216+k) < 2 ∨
    (2 ≤ smallFactor (216+k) ∧ smallFactor (216+k) < (216+k) ∧ (216+k) % smallFactor (216+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_10 : ∀ k ∈ List.range 24, (240+k) ∈ P ∨ (240+k) < 2 ∨
    (2 ≤ smallFactor (240+k) ∧ smallFactor (240+k) < (240+k) ∧ (240+k) % smallFactor (240+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_11 : ∀ k ∈ List.range 24, (264+k) ∈ P ∨ (264+k) < 2 ∨
    (2 ≤ smallFactor (264+k) ∧ smallFactor (264+k) < (264+k) ∧ (264+k) % smallFactor (264+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_12 : ∀ k ∈ List.range 24, (288+k) ∈ P ∨ (288+k) < 2 ∨
    (2 ≤ smallFactor (288+k) ∧ smallFactor (288+k) < (288+k) ∧ (288+k) % smallFactor (288+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_13 : ∀ k ∈ List.range 24, (312+k) ∈ P ∨ (312+k) < 2 ∨
    (2 ≤ smallFactor (312+k) ∧ smallFactor (312+k) < (312+k) ∧ (312+k) % smallFactor (312+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_14 : ∀ k ∈ List.range 24, (336+k) ∈ P ∨ (336+k) < 2 ∨
    (2 ≤ smallFactor (336+k) ∧ smallFactor (336+k) < (336+k) ∧ (336+k) % smallFactor (336+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_15 : ∀ k ∈ List.range 24, (360+k) ∈ P ∨ (360+k) < 2 ∨
    (2 ≤ smallFactor (360+k) ∧ smallFactor (360+k) < (360+k) ∧ (360+k) % smallFactor (360+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_16 : ∀ k ∈ List.range 24, (384+k) ∈ P ∨ (384+k) < 2 ∨
    (2 ≤ smallFactor (384+k) ∧ smallFactor (384+k) < (384+k) ∧ (384+k) % smallFactor (384+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_17 : ∀ k ∈ List.range 24, (408+k) ∈ P ∨ (408+k) < 2 ∨
    (2 ≤ smallFactor (408+k) ∧ smallFactor (408+k) < (408+k) ∧ (408+k) % smallFactor (408+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_18 : ∀ k ∈ List.range 24, (432+k) ∈ P ∨ (432+k) < 2 ∨
    (2 ≤ smallFactor (432+k) ∧ smallFactor (432+k) < (432+k) ∧ (432+k) % smallFactor (432+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_19 : ∀ k ∈ List.range 24, (456+k) ∈ P ∨ (456+k) < 2 ∨
    (2 ≤ smallFactor (456+k) ∧ smallFactor (456+k) < (456+k) ∧ (456+k) % smallFactor (456+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_20 : ∀ k ∈ List.range 24, (480+k) ∈ P ∨ (480+k) < 2 ∨
    (2 ≤ smallFactor (480+k) ∧ smallFactor (480+k) < (480+k) ∧ (480+k) % smallFactor (480+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_21 : ∀ k ∈ List.range 24, (504+k) ∈ P ∨ (504+k) < 2 ∨
    (2 ≤ smallFactor (504+k) ∧ smallFactor (504+k) < (504+k) ∧ (504+k) % smallFactor (504+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_22 : ∀ k ∈ List.range 24, (528+k) ∈ P ∨ (528+k) < 2 ∨
    (2 ≤ smallFactor (528+k) ∧ smallFactor (528+k) < (528+k) ∧ (528+k) % smallFactor (528+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_23 : ∀ k ∈ List.range 24, (552+k) ∈ P ∨ (552+k) < 2 ∨
    (2 ≤ smallFactor (552+k) ∧ smallFactor (552+k) < (552+k) ∧ (552+k) % smallFactor (552+k) = 0) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma comp_block_24 : ∀ k ∈ List.range 18, (576+k) ∈ P ∨ (576+k) < 2 ∨
    (2 ≤ smallFactor (576+k) ∧ smallFactor (576+k) < (576+k) ∧ (576+k) % smallFactor (576+k) = 0) := by decide +kernel
lemma composite_certificate : ∀ n ∈ List.range 594, n ∈ P ∨ n < 2 ∨
    (2 ≤ smallFactor n ∧ smallFactor n < n ∧ n % smallFactor n = 0) := by
  intro n hn
  have hnlt := List.mem_range.1 hn
  by_cases h0 : n < 24
  · simpa only [Nat.zero_add] using comp_block_0 n (List.mem_range.2 h0)
  by_cases h1 : n < 48
  · have he : n=24+(n-24) := by omega
    have hr : n-24 < 24 := by omega
    simpa only [←he] using comp_block_1 (n-24) (List.mem_range.2 hr)
  by_cases h2 : n < 72
  · have he : n=48+(n-48) := by omega
    have hr : n-48 < 24 := by omega
    simpa only [←he] using comp_block_2 (n-48) (List.mem_range.2 hr)
  by_cases h3 : n < 96
  · have he : n=72+(n-72) := by omega
    have hr : n-72 < 24 := by omega
    simpa only [←he] using comp_block_3 (n-72) (List.mem_range.2 hr)
  by_cases h4 : n < 120
  · have he : n=96+(n-96) := by omega
    have hr : n-96 < 24 := by omega
    simpa only [←he] using comp_block_4 (n-96) (List.mem_range.2 hr)
  by_cases h5 : n < 144
  · have he : n=120+(n-120) := by omega
    have hr : n-120 < 24 := by omega
    simpa only [←he] using comp_block_5 (n-120) (List.mem_range.2 hr)
  by_cases h6 : n < 168
  · have he : n=144+(n-144) := by omega
    have hr : n-144 < 24 := by omega
    simpa only [←he] using comp_block_6 (n-144) (List.mem_range.2 hr)
  by_cases h7 : n < 192
  · have he : n=168+(n-168) := by omega
    have hr : n-168 < 24 := by omega
    simpa only [←he] using comp_block_7 (n-168) (List.mem_range.2 hr)
  by_cases h8 : n < 216
  · have he : n=192+(n-192) := by omega
    have hr : n-192 < 24 := by omega
    simpa only [←he] using comp_block_8 (n-192) (List.mem_range.2 hr)
  by_cases h9 : n < 240
  · have he : n=216+(n-216) := by omega
    have hr : n-216 < 24 := by omega
    simpa only [←he] using comp_block_9 (n-216) (List.mem_range.2 hr)
  by_cases h10 : n < 264
  · have he : n=240+(n-240) := by omega
    have hr : n-240 < 24 := by omega
    simpa only [←he] using comp_block_10 (n-240) (List.mem_range.2 hr)
  by_cases h11 : n < 288
  · have he : n=264+(n-264) := by omega
    have hr : n-264 < 24 := by omega
    simpa only [←he] using comp_block_11 (n-264) (List.mem_range.2 hr)
  by_cases h12 : n < 312
  · have he : n=288+(n-288) := by omega
    have hr : n-288 < 24 := by omega
    simpa only [←he] using comp_block_12 (n-288) (List.mem_range.2 hr)
  by_cases h13 : n < 336
  · have he : n=312+(n-312) := by omega
    have hr : n-312 < 24 := by omega
    simpa only [←he] using comp_block_13 (n-312) (List.mem_range.2 hr)
  by_cases h14 : n < 360
  · have he : n=336+(n-336) := by omega
    have hr : n-336 < 24 := by omega
    simpa only [←he] using comp_block_14 (n-336) (List.mem_range.2 hr)
  by_cases h15 : n < 384
  · have he : n=360+(n-360) := by omega
    have hr : n-360 < 24 := by omega
    simpa only [←he] using comp_block_15 (n-360) (List.mem_range.2 hr)
  by_cases h16 : n < 408
  · have he : n=384+(n-384) := by omega
    have hr : n-384 < 24 := by omega
    simpa only [←he] using comp_block_16 (n-384) (List.mem_range.2 hr)
  by_cases h17 : n < 432
  · have he : n=408+(n-408) := by omega
    have hr : n-408 < 24 := by omega
    simpa only [←he] using comp_block_17 (n-408) (List.mem_range.2 hr)
  by_cases h18 : n < 456
  · have he : n=432+(n-432) := by omega
    have hr : n-432 < 24 := by omega
    simpa only [←he] using comp_block_18 (n-432) (List.mem_range.2 hr)
  by_cases h19 : n < 480
  · have he : n=456+(n-456) := by omega
    have hr : n-456 < 24 := by omega
    simpa only [←he] using comp_block_19 (n-456) (List.mem_range.2 hr)
  by_cases h20 : n < 504
  · have he : n=480+(n-480) := by omega
    have hr : n-480 < 24 := by omega
    simpa only [←he] using comp_block_20 (n-480) (List.mem_range.2 hr)
  by_cases h21 : n < 528
  · have he : n=504+(n-504) := by omega
    have hr : n-504 < 24 := by omega
    simpa only [←he] using comp_block_21 (n-504) (List.mem_range.2 hr)
  by_cases h22 : n < 552
  · have he : n=528+(n-528) := by omega
    have hr : n-528 < 24 := by omega
    simpa only [←he] using comp_block_22 (n-528) (List.mem_range.2 hr)
  by_cases h23 : n < 576
  · have he : n=552+(n-552) := by omega
    have hr : n-552 < 24 := by omega
    simpa only [←he] using comp_block_23 (n-552) (List.mem_range.2 hr)
  have he : n=576+(n-576) := by omega
  have hr : n-576 < 18 := by omega
  simpa only [←he] using comp_block_24 (n-576) (List.mem_range.2 hr)
lemma prime_iff_P (n : ℕ) (hn : n < 594) : Nat.Prime n ↔ n ∈ P := by
  constructor
  · intro hp
    rcases composite_certificate n (List.mem_range.2 hn) with hmem | hsmall | ⟨hd2,hdn,hd⟩
    · exact hmem
    · have ht := hp.two_le;omega
    · have hdiv : smallFactor n ∣ n := Nat.dvd_of_mod_eq_zero hd
      rcases hp.eq_one_or_self_of_dvd (smallFactor n) hdiv with h | h <;> omega
  · exact P_sound n

lemma prime_range : (Finset.range 594).filter Nat.Prime = P := by
  ext n
  constructor
  · intro h
    obtain ⟨hr,hp⟩ := Finset.mem_filter.1 h
    exact (prime_iff_P n (Finset.mem_range.1 hr)).1 hp
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (P_bound n h),P_sound n h⟩

lemma q_2 : decide (Q 2) = false := by decide +kernel
lemma q_3 : decide (Q 3) = false := by decide +kernel
lemma q_5 : decide (Q 5) = false := by decide +kernel
lemma q_7 : decide (Q 7) = false := by decide +kernel
lemma q_11 : decide (Q 11) = false := by decide +kernel
lemma q_13 : decide (Q 13) = false := by decide +kernel
lemma q_17 : decide (Q 17) = false := by decide +kernel
lemma q_19 : decide (Q 19) = false := by decide +kernel
lemma q_23 : decide (Q 23) = false := by decide +kernel
lemma q_29 : decide (Q 29) = false := by decide +kernel
lemma q_31 : decide (Q 31) = false := by decide +kernel
lemma q_37 : decide (Q 37) = false := by decide +kernel
lemma q_41 : decide (Q 41) = false := by decide +kernel
lemma q_43 : decide (Q 43) = false := by decide +kernel
lemma q_47 : decide (Q 47) = false := by decide +kernel
lemma q_53 : decide (Q 53) = false := by decide +kernel
lemma q_59 : decide (Q 59) = false := by decide +kernel
lemma q_61 : decide (Q 61) = false := by decide +kernel
lemma q_67 : decide (Q 67) = false := by decide +kernel
lemma q_71 : decide (Q 71) = false := by decide +kernel
lemma q_73 : decide (Q 73) = false := by decide +kernel
lemma q_79 : decide (Q 79) = false := by decide +kernel
lemma q_83 : decide (Q 83) = false := by decide +kernel
lemma q_89 : decide (Q 89) = false := by decide +kernel
lemma q_97 : decide (Q 97) = false := by decide +kernel
lemma q_101 : decide (Q 101) = false := by decide +kernel
lemma q_103 : decide (Q 103) = true := by decide +kernel
lemma q_107 : decide (Q 107) = true := by decide +kernel
lemma q_109 : decide (Q 109) = false := by decide +kernel
lemma q_113 : decide (Q 113) = false := by decide +kernel
lemma q_127 : decide (Q 127) = false := by decide +kernel
lemma q_131 : decide (Q 131) = false := by decide +kernel
lemma q_137 : decide (Q 137) = false := by decide +kernel
lemma q_139 : decide (Q 139) = false := by decide +kernel
lemma q_149 : decide (Q 149) = false := by decide +kernel
lemma q_151 : decide (Q 151) = false := by decide +kernel
lemma q_157 : decide (Q 157) = false := by decide +kernel
lemma q_163 : decide (Q 163) = true := by decide +kernel
lemma q_167 : decide (Q 167) = true := by decide +kernel
lemma q_173 : decide (Q 173) = false := by decide +kernel
lemma q_179 : decide (Q 179) = false := by decide +kernel
lemma q_181 : decide (Q 181) = false := by decide +kernel
lemma q_191 : decide (Q 191) = false := by decide +kernel
lemma q_193 : decide (Q 193) = true := by decide +kernel
lemma q_197 : decide (Q 197) = true := by decide +kernel
lemma q_199 : decide (Q 199) = false := by decide +kernel
lemma q_211 : decide (Q 211) = false := by decide +kernel
lemma q_223 : decide (Q 223) = false := by decide +kernel
lemma q_227 : decide (Q 227) = false := by decide +kernel
lemma q_229 : decide (Q 229) = true := by decide +kernel
lemma q_233 : decide (Q 233) = true := by decide +kernel
lemma q_239 : decide (Q 239) = false := by decide +kernel
lemma q_241 : decide (Q 241) = false := by decide +kernel
lemma q_251 : decide (Q 251) = false := by decide +kernel
lemma q_257 : decide (Q 257) = true := by decide +kernel
lemma q_263 : decide (Q 263) = false := by decide +kernel
lemma q_269 : decide (Q 269) = false := by decide +kernel
lemma q_271 : decide (Q 271) = true := by decide +kernel
lemma q_277 : decide (Q 277) = false := by decide +kernel
lemma q_281 : decide (Q 281) = false := by decide +kernel
lemma q_283 : decide (Q 283) = true := by decide +kernel
lemma q_293 : decide (Q 293) = false := by decide +kernel
lemma q_307 : decide (Q 307) = false := by decide +kernel
lemma q_311 : decide (Q 311) = false := by decide +kernel
lemma q_313 : decide (Q 313) = true := by decide +kernel
lemma q_317 : decide (Q 317) = true := by decide +kernel
lemma q_331 : decide (Q 331) = false := by decide +kernel
lemma q_337 : decide (Q 337) = false := by decide +kernel
lemma q_347 : decide (Q 347) = true := by decide +kernel
lemma q_349 : decide (Q 349) = false := by decide +kernel
lemma q_353 : decide (Q 353) = false := by decide +kernel
lemma q_359 : decide (Q 359) = true := by decide +kernel
lemma q_367 : decide (Q 367) = false := by decide +kernel
lemma q_373 : decide (Q 373) = false := by decide +kernel
lemma q_379 : decide (Q 379) = false := by decide +kernel
lemma q_383 : decide (Q 383) = true := by decide +kernel
lemma q_389 : decide (Q 389) = false := by decide +kernel
lemma q_397 : decide (Q 397) = true := by decide +kernel
lemma q_401 : decide (Q 401) = true := by decide +kernel
lemma q_409 : decide (Q 409) = false := by decide +kernel
lemma q_419 : decide (Q 419) = false := by decide +kernel
lemma q_421 : decide (Q 421) = false := by decide +kernel
lemma q_431 : decide (Q 431) = true := by decide +kernel
lemma q_433 : decide (Q 433) = true := by decide +kernel
lemma q_439 : decide (Q 439) = false := by decide +kernel
lemma q_443 : decide (Q 443) = false := by decide +kernel
lemma q_449 : decide (Q 449) = false := by decide +kernel
lemma q_457 : decide (Q 457) = true := by decide +kernel
lemma q_461 : decide (Q 461) = false := by decide +kernel
lemma q_463 : decide (Q 463) = true := by decide +kernel
lemma q_467 : decide (Q 467) = true := by decide +kernel
lemma q_479 : decide (Q 479) = false := by decide +kernel
lemma q_487 : decide (Q 487) = false := by decide +kernel
lemma q_491 : decide (Q 491) = false := by decide +kernel
lemma q_499 : decide (Q 499) = false := by decide +kernel
lemma q_503 : decide (Q 503) = false := by decide +kernel
lemma q_509 : decide (Q 509) = false := by decide +kernel
lemma q_521 : decide (Q 521) = false := by decide +kernel
lemma q_523 : decide (Q 523) = true := by decide +kernel
lemma q_541 : decide (Q 541) = false := by decide +kernel
lemma q_547 : decide (Q 547) = false := by decide +kernel
lemma q_557 : decide (Q 557) = true := by decide +kernel
lemma q_563 : decide (Q 563) = true := by decide +kernel
lemma q_569 : decide (Q 569) = false := by decide +kernel
lemma q_571 : decide (Q 571) = false := by decide +kernel
lemma q_577 : decide (Q 577) = false := by decide +kernel
lemma q_587 : decide (Q 587) = true := by decide +kernel
lemma q_593 : decide (Q 593) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma seq_list_0 : ps0.filter (fun n => decide (Q n)) = ss0 := by
  simp only [ps0,ss0,List.filter_cons,List.filter_nil,q_2,q_3,q_5,q_7,q_11,q_13,q_17,q_19,q_23,q_29,q_31,q_37,q_41,q_43,q_47,q_53,q_59,q_61,q_67,q_71,q_73,q_79,q_83,q_89,q_97,q_101,q_103,Bool.false_eq_true,ite_true,ite_false]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma seq_list_1 : ps1.filter (fun n => decide (Q n)) = ss1 := by
  simp only [ps1,ss1,List.filter_cons,List.filter_nil,q_107,q_109,q_113,q_127,q_131,q_137,q_139,q_149,q_151,q_157,q_163,q_167,q_173,q_179,q_181,q_191,q_193,q_197,q_199,q_211,q_223,q_227,q_229,q_233,q_239,q_241,q_251,Bool.false_eq_true,ite_true,ite_false]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma seq_list_2 : ps2.filter (fun n => decide (Q n)) = ss2 := by
  simp only [ps2,ss2,List.filter_cons,List.filter_nil,q_257,q_263,q_269,q_271,q_277,q_281,q_283,q_293,q_307,q_311,q_313,q_317,q_331,q_337,q_347,q_349,q_353,q_359,q_367,q_373,q_379,q_383,q_389,q_397,q_401,q_409,q_419,Bool.false_eq_true,ite_true,ite_false]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma seq_list_3 : ps3.filter (fun n => decide (Q n)) = ss3 := by
  simp only [ps3,ss3,List.filter_cons,List.filter_nil,q_421,q_431,q_433,q_439,q_443,q_449,q_457,q_461,q_463,q_467,q_479,q_487,q_491,q_499,q_503,q_509,q_521,q_523,q_541,q_547,q_557,q_563,q_569,q_571,q_577,q_587,q_593,Bool.false_eq_true,ite_true,ite_false]
lemma seq_lists : ps.filter (fun n => decide (Q n)) = ss := by
  simp only [ps,ss,List.filter_append,seq_list_0,seq_list_1,seq_list_2,seq_list_3]
lemma seq_filter : P.filter Q = S := by
  apply Finset.val_injective
  change ((ps.filter (fun n => decide (Q n))) : Multiset ℕ) = (ss : Multiset ℕ)
  rw [seq_lists]
lemma seq_range : (Finset.range 594).filter inSequence = S := by
  have he : (Finset.range 594).filter inSequence =
      ((Finset.range 594).filter Nat.Prime).filter Q := by
    ext n
    simp [inSequence,Q,and_assoc]
  rw [he,prime_range,seq_filter]
lemma sequence_iff_S (n : ℕ) (hn : n < 594) : inSequence n ↔ n ∈ S := by
  rw [←seq_range]
  simp only [Finset.mem_filter,Finset.mem_range,hn,true_and]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma ordinary_count : count ordinaryPair 589 = 27 := by
  change ((Finset.range 590).filter ordinaryPair).card=27
  have he : (Finset.range 590).filter ordinaryPair = P.filter (fun n => n+4 ∈ P) := by
    ext n
    constructor
    · intro h
      obtain ⟨hr,hp,hq⟩ := Finset.mem_filter.1 h
      have hn := Finset.mem_range.1 hr
      exact Finset.mem_filter.2 ⟨(prime_iff_P n (by omega)).1 hp,(prime_iff_P (n+4) (by omega)).1 hq⟩
    · intro h
      obtain ⟨hp,hq⟩ := Finset.mem_filter.1 h
      have hn := P_bound (n+4) hq
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),(P_sound n hp),(P_sound (n+4) hq)⟩
  exact (congrArg Finset.card he).trans (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma sequence_count : count inSequence 593 = 28 := by
  change ((Finset.range 594).filter inSequence).card=28
  exact (congrArg Finset.card seq_range).trans (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma pairs_count : count sequencePair 589 = 7 := by
  change ((Finset.range 590).filter sequencePair).card=7
  have he : (Finset.range 590).filter sequencePair = S.filter (fun n => n+4 ∈ S) := by
    ext n
    constructor
    · intro h
      obtain ⟨hr,hp,hq⟩ := Finset.mem_filter.1 h
      have hn := Finset.mem_range.1 hr
      exact Finset.mem_filter.2 ⟨(sequence_iff_S n (by omega)).1 hp,(sequence_iff_S (n+4) (by omega)).1 hq⟩
    · intro h
      obtain ⟨hp,hq⟩ := Finset.mem_filter.1 h
      have hb : ∀ m ∈ S, m < 594 := by decide +kernel
      have hn := hb (n+4) hq
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),(sequence_iff_S n (by omega)).2 hp,(sequence_iff_S (n+4) (by omega)).2 hq⟩
  exact (congrArg Finset.card he).trans (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma primes_count : count Nat.Prime 593 = 108 := by
  change ((Finset.range 594).filter Nat.Prime).card=108
  exact (congrArg Finset.card prime_range).trans (by decide +kernel)
lemma four_counts : count ordinaryPair 589 = 27 ∧ count inSequence 593 = 28 ∧
    count sequencePair 589 = 7 ∧ count Nat.Prime 593 = 108 :=
  ⟨ordinary_count,sequence_count,pairs_count,primes_count⟩

theorem whole : ¬ (∀ x : ℕ, 107 ≤ x →
    count ordinaryPair (x-4) * count inSequence x <
      count sequencePair (x-4) * count Nat.Prime x) := by
  intro h
  have hh := h 593 (by decide)
  have hc := four_counts
  simp only [show (593:ℕ)-4=589 by decide,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2] at hh
  omega
end OMA.S_oeis_a178527

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178527.main) := OMA.S_oeis_a178527.whole
