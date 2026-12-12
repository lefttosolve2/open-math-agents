import OMAReductions.R_oeis_a338119_R3

/-!
# Exact classification of the first 131072 integers for A338119

Write 4^k = 2p and, up to swapping, (x,y,z) = (u+q,u-q,p-u).
For each p and u, translate the bitset of twice the squares by
2u² + (p-u)². Translate the union of these bitsets by each square w².
This avoids enumerating triples for each n separately. The kernel
verifies the complete complement by a single equality of naturals.
-/

open OMA.S_oeis_a338119

private def gather (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => gather f k ||| f k

private lemma gather_iff (f : ℕ → ℕ) (k n : ℕ) :
    (gather f k).testBit n = true ↔ ∃ i < k, (f i).testBit n = true := by
  induction k with
  | zero => simp [gather]
  | succ k ih =>
    rw [gather,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [Nat.lt_succ_iff,Nat.le_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left]

private def layer (p : ℕ) : ℕ :=
  gather (fun u => gather (fun q => 2^(2*q^2)) (u+1) <<< (2*u^2+(p-u)^2)) (p+1)

private lemma layer_iff (p n : ℕ) :
    (layer p).testBit n = true ↔
      ∃ u ≤ p, ∃ q ≤ u, n = 2*u^2 + (p-u)^2 + 2*q^2 := by
  simp only [layer,gather_iff,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.lt_succ_iff,Nat.testBit_two_pow]
  constructor
  · rintro ⟨u,hu,hle,q,hq,h⟩
    exact ⟨u,hu,q,hq,by omega⟩
  · rintro ⟨u,hu,q,hq,h⟩
    exact ⟨u,hu,by omega,q,hq,by omega⟩

private lemma layer_sound {p n k : ℕ} (h : (layer p).testBit n = true)
    (hk : 0 < k) (hp : 2*p = 4^k) (w : ℕ) : Rep (n+w^2) := by
  obtain ⟨u,hu,q,hq,rfl⟩ := (layer_iff p n).mp h
  refine ⟨u+q,u-q,p-u,w,k,hk,by omega,?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_sub_cancel_left]
  ring

private lemma layer_complete {x y z p : ℕ} (h : x + y + 2*z = 2*p) :
    (layer p).testBit (x^2+y^2+z^2) = true := by
  rw [layer_iff]
  let u := p-z
  have hu : u ≤ p := by unfold u; omega
  have he : x+y = 2*u := by unfold u; omega
  have hz : p-u = z := by unfold u; omega
  refine ⟨u,hu,?_⟩
  rcases le_total x y with hxy | hxy
  · refine ⟨u-x,by omega,?_⟩
    rw [hz]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show x ≤ u by omega)
    rw [show y = x+d+d by omega,hd,Nat.add_sub_cancel_left]
    ring
  · refine ⟨u-y,by omega,?_⟩
    rw [hz]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show y ≤ u by omega)
    rw [show x = y+d+d by omega,hd,Nat.add_sub_cancel_left]
    ring

private def seeds : ℕ := layer 2 ||| layer 8 ||| layer 32 ||| layer 128
private def covered : ℕ := gather (fun w => seeds <<< (w^2)) 363

private lemma covered_iff (n : ℕ) (hn : n < 131072) :
    covered.testBit n = true ↔ Rep n := by
  simp only [covered,gather_iff,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    seeds,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro ⟨w,_,hw,h⟩
    rw [← Nat.sub_add_cancel hw]
    rcases h with ((h|h)|h)|h
    · exact layer_sound (k:=1) h (by decide) (by decide) w
    · exact layer_sound (k:=2) h (by decide) (by decide) w
    · exact layer_sound (k:=3) h (by decide) (by decide) w
    · exact layer_sound (k:=4) h (by decide) (by decide) w
  · rintro ⟨x,y,z,w,k,hk,hp,rfl⟩
    have bw : w < 363 := by nlinarith
    have bk : k < 5 := by
      by_contra! h
      have hbig : 1024 ≤ x+y+2*z := by
        rw [hp]
        exact Nat.pow_le_pow_right (by decide : 0 < 4) h
      have hc : (x+y+2*z)^2 ≤ 6*(x^2+y^2+z^2) := by
        zify
        nlinarith only [sq_nonneg (2*x-z : ℤ),sq_nonneg (2*y-z : ℤ),sq_nonneg (x-y : ℤ)]
      nlinarith
    refine ⟨w,bw,by omega,?_⟩
    rw [Nat.add_sub_cancel]
    interval_cases k
    · exact Or.inl (Or.inl (Or.inl (layer_complete hp)))
    · exact Or.inl (Or.inl (Or.inr (layer_complete hp)))
    · exact Or.inl (Or.inr (layer_complete hp))
    · exact Or.inr (layer_complete hp)

private def excluded : ℕ → ℕ
  | 0 => 5
  | k+1 => excluded k ||| (excluded k <<< (8*2^k))

private lemma excluded_iff (k n : ℕ) :
    (excluded k).testBit n = true ↔ n < 8*2^k ∧ (n%8 = 0 ∨ n%8 = 2) := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · have h : excluded 0 < 2^n :=
        lt_of_lt_of_le (by decide : excluded 0 < 2^8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h]
      simp [hn]
  | succ k ih =>
    rw [excluded,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih,ih,pow_succ]
    omega

private def bits : List ℕ → ℕ
  | [] => 0
  | n :: l => 2^n ||| bits l

private theorem bits_iff (l : List ℕ) (n : ℕ) :
    (bits l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,List.mem_cons,ih,eq_comm (a:=a)]

private def exceptions : List ℕ :=
  [1, 15, 22, 23, 27, 31, 36, 37, 38, 183, 193, 223, 237, 254, 279, 283, 285, 310, 311, 325,
   331, 343, 349, 358, 359, 379, 381, 389, 399, 421, 429, 430, 436, 447, 463, 465, 471, 475, 479,
   483, 503, 511, 513, 516, 523, 541, 547, 553, 555, 556, 557, 559, 563, 565, 566, 598, 599, 603,
   604, 611, 625, 631, 639, 645, 647, 649, 651, 661, 663, 4823, 5439, 5693, 6133, 6197, 6267, 6543,
   6575, 6589, 6869, 7033, 7443, 7753, 7823, 7839, 8003, 8181, 8205, 8299, 8503, 8559, 8583, 8629,
   8651, 8759, 8853, 8861, 8869, 8899, 9193, 9255, 9263, 9411, 9571, 9589, 9645, 9651, 9707, 9787,
   9833, 9893, 9981, 10193, 10299, 10301, 10323, 10333, 10435, 10476, 10501, 10573, 10785, 10801,
   10813, 10839]

set_option maxRecDepth 4096 in
private lemma certificate :
    ((covered ||| excluded 14) ^^^ (2^131072-1)) &&& (2^131072-1) = bits exceptions := by
  decide +kernel

private lemma classification : S ∩ Set.Iio 131072 = (exceptions.toFinset : Set ℕ) := by
  ext n
  rw [Set.mem_inter_iff,Set.mem_Iio,Finset.mem_coe,List.mem_toFinset,← bits_iff,← certificate,
    Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one]
  by_cases h : n < 131072
  · have he := excluded_iff 14 n
    rw [show 8*2^14 = 131072 by decide] at he
    simp only [h,true_and] at he
    have hb : ∀ a b : Bool, ((a || b) ^^ true) = true ↔ ¬ a = true ∧ ¬ b = true := by decide
    simp only [S,Set.mem_ofPred_eq,h,decide_true,and_true,Bool.and_true]
    rw [hb,covered_iff n h,he]
    constructor
    · rintro ⟨_,h₀,h₂,hn⟩
      exact ⟨hn,not_or.mpr ⟨h₀,h₂⟩⟩
    · rintro ⟨hn,he⟩
      obtain ⟨h₀,h₂⟩ := not_or.mp he
      exact ⟨by omega,h₀,h₂,hn⟩
  · simp [h]

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a338119_R3.H2 := by
  have h : exceptions.Nodup ∧ exceptions.length = 124 ∧ 10839 ∈ exceptions ∧
      ∀ x ∈ exceptions, x ≤ 10839 := by decide +kernel
  unfold OMA.R_oeis_a338119_R3.H2
  rw [classification, Set.ncard_coe_finset,List.toFinset_card_of_nodup h.1]
  exact ⟨h.2.1, List.mem_toFinset.mpr h.2.2.1,
    fun x hx => h.2.2.2 x (List.mem_toFinset.mp hx)⟩
