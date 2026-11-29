import OMAStatements.S_oeis_a248736

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a248736.Disproof

open scoped Classical

/-- Restricted integer partitions of `n` whose parts are all at most `k`. -/
abbrev PartLe (n k : ℕ) := {p : Nat.Partition n // ∀ x ∈ p.parts, x ≤ k}

/-- Number of partitions of `n` with all parts at most `k`. -/
noncomputable def partCountMax (n k : ℕ) : ℕ := Fintype.card (PartLe n k)

private lemma partCountMax_self (n : ℕ) : partCountMax n n = partitionCount n := by
  unfold partCountMax partitionCount
  refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun p x hx => ?_)
  calc x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
    _ = n := p.parts_sum

private lemma partCountMax_zero (k : ℕ) : partCountMax 0 k = 1 := by
  unfold partCountMax
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, by simp, by simp⟩, by simp⟩, ?_⟩
  rintro ⟨p, hp⟩
  apply Subtype.ext
  apply Nat.Partition.ext
  change p.parts = 0
  by_contra hne
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos : 0 < x := p.parts_pos hx
  have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
  rw [p.parts_sum] at hle
  omega

private lemma partCountMax_succ_zero (n : ℕ) : partCountMax (n + 1) 0 = 0 := by
  unfold partCountMax
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, hp⟩ => ?_⟩
  have hne : p.parts ≠ 0 := by
    intro h0
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos : 0 < x := p.parts_pos hx
  have hle : x ≤ 0 := hp x hx
  omega

private lemma partCountMax_succ (n k : ℕ) :
    partCountMax n (k + 1) =
      partCountMax n k + if k + 1 ≤ n then partCountMax (n - (k + 1)) (k + 1) else 0 := by
  unfold partCountMax
  split_ifs with hkn
  · rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ =>
          if hmem : k + 1 ∈ p.parts then
            Sum.inr ⟨⟨p.parts.erase (k + 1),
              fun {i} hi => p.parts_pos (Multiset.mem_of_mem_erase hi),
              by
                have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
                rw [Multiset.sum_cons, p.parts_sum] at hsum
                omega⟩,
              fun x hx => hp x (Multiset.mem_of_mem_erase hx)⟩
          else
            Sum.inl ⟨p, fun x hx => by
              have hle := hp x hx
              have hne : x ≠ k + 1 := fun h => hmem (h ▸ hx)
              omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨p, hp⟩ => ⟨p, fun x hx => Nat.le_succ_of_le (hp x hx)⟩
          | Sum.inr ⟨q, hq⟩ =>
            ⟨⟨(k + 1) ::ₘ q.parts,
              fun {i} hi => by
                rcases Multiset.mem_cons.mp hi with rfl | hi'
                · omega
                · exact q.parts_pos hi',
              by
                rw [Multiset.sum_cons, q.parts_sum]
                omega⟩,
              fun x hx => by
                rcases Multiset.mem_cons.mp hx with rfl | hx'
                · exact le_rfl
                · exact hq x hx'⟩
        left_inv := fun ⟨p, hp⟩ => by
          by_cases hmem : k + 1 ∈ p.parts
          · simp only [dif_pos hmem]
            apply Subtype.ext
            apply Nat.Partition.ext
            exact Multiset.cons_erase hmem
          · simp only [dif_neg hmem]
        right_inv := fun s => by
          rcases s with ⟨p, hp⟩ | ⟨q, hq⟩
          · have hnotmem : k + 1 ∉ p.parts := fun h => by
              have := hp (k + 1) h
              omega
            simp only [dif_neg hnotmem]
          · have hmem : k + 1 ∈ (k + 1) ::ₘ q.parts := Multiset.mem_cons_self _ _
            simp only [dif_pos hmem]
            apply congrArg Sum.inr
            apply Subtype.ext
            apply Nat.Partition.ext
            exact Multiset.erase_cons_head (k + 1) q.parts }
  · rw [add_zero]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ =>
          ⟨p, fun x hx => by
            have hle := hp x hx
            have hle_n : x ≤ n := (Multiset.le_sum_of_mem hx).trans_eq p.parts_sum
            omega⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, fun x hx => Nat.le_succ_of_le (hp x hx)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Single DP transition adding part size `k + 1` to the table `rest`, accumulating in reverse. -/
def stepAux (k : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | a :: rest, acc => stepAux k rest ((a + acc.getD k 0) :: acc)

/-- Bottom-up DP row for `partCountMax n k` over `0 ≤ n ≤ 60`. -/
def partRow : ℕ → List ℕ
  | 0 => 1 :: List.replicate 60 0
  | k + 1 => stepAux k (partRow k) []

private lemma stepAux_spec (k : ℕ) :
    ∀ (rest acc : List ℕ),
      (∀ j (hj : j < acc.length), acc[j] = partCountMax (acc.length - 1 - j) (k + 1)) →
      (∀ i (hi : i < rest.length), rest[i] = partCountMax (acc.length + i) k) →
      (stepAux k rest acc).length = acc.length + rest.length ∧
      ∀ m (hm : m < (stepAux k rest acc).length),
        (stepAux k rest acc)[m] = partCountMax m (k + 1)
  | [], acc, hacc, _ => by
    simp only [stepAux, List.length_reverse, List.length_nil, add_zero]
    refine ⟨trivial, fun m hm => ?_⟩
    rw [List.getElem_reverse]
    have hidx : acc.length - 1 - m < acc.length := by omega
    rw [hacc (acc.length - 1 - m) hidx]
    congr 1
    omega
  | a :: rest, acc, hacc, hrest => by
    simp only [stepAux]
    have ha : a = partCountMax acc.length k := by
      have h0 := hrest 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at h0
      exact h0
    have hgetD : acc.getD k 0 =
        if k + 1 ≤ acc.length then partCountMax (acc.length - (k + 1)) (k + 1) else 0 := by
      by_cases hk : k < acc.length
      · have hle : k + 1 ≤ acc.length := hk
        rw [if_pos hle, List.getD_eq_getElem _ _ hk, hacc k hk]
        congr 1
        omega
      · have hle : ¬ k + 1 ≤ acc.length := by omega
        rw [if_neg hle, List.getD_eq_default _ _ (by omega)]
    have hnew : a + acc.getD k 0 = partCountMax acc.length (k + 1) := by
      rw [ha, hgetD, ← partCountMax_succ]
    have ih := stepAux_spec k rest ((a + acc.getD k 0) :: acc)
      (fun j hj => by
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          exact hnew
        | succ j' =>
          simp only [List.getElem_cons_succ, List.length_cons]
          have hj' : j' < acc.length := by
            simp only [List.length_cons] at hj
            omega
          rw [hacc j' hj']
          congr 1
          omega)
      (fun i hi => by
        have hi' : i + 1 < (a :: rest).length := by simp [hi]
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrest (i + 1) hi')
    rcases ih with ⟨hlen, hget⟩
    refine ⟨?_, hget⟩
    simp only [List.length_cons] at hlen ⊢
    omega

private lemma partRow_spec (k : ℕ) :
    (partRow k).length = 61 ∧ ∀ m (hm : m < (partRow k).length), (partRow k)[m] = partCountMax m k := by
  induction k with
  | zero =>
    refine ⟨by decide, fun m hm => ?_⟩
    cases m with
    | zero =>
      simpa [partRow] using (partCountMax_zero 0).symm
    | succ m' =>
      have hm' : m' < 60 := by
        simp [partRow] at hm
        omega
      simp only [partRow, List.getElem_cons_succ, List.getElem_replicate]
      exact (partCountMax_succ_zero m').symm
  | succ k ih =>
    rcases ih with ⟨hlen, hget⟩
    have hstep := stepAux_spec k (partRow k) []
      (fun j hj => by simp at hj)
      (fun i hi => by simpa using hget i hi)
    rcases hstep with ⟨hlen', hget'⟩
    refine ⟨?_, hget'⟩
    simp only [partRow, hlen', List.length_nil, zero_add, hlen]

private lemma partRow_add_10 (k : ℕ) :
    partRow (k + 10) =
      stepAux (k + 9) (stepAux (k + 8) (stepAux (k + 7) (stepAux (k + 6)
        (stepAux (k + 5) (stepAux (k + 4) (stepAux (k + 3) (stepAux (k + 2)
          (stepAux (k + 1) (stepAux k (partRow k) []) []) []) []) []) []) []) []) []) [] := rfl

private lemma partRow_10 : partRow 10 =
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423,
     530, 653, 807, 984, 1204, 1455, 1761, 2112, 2534, 3015, 3590, 4242, 5013, 5888,
     6912, 8070, 9418, 10936, 12690, 14663, 16928, 19466, 22367, 25608, 29292, 33401,
     38047, 43214, 49037, 55494, 62740, 70760, 79725, 89623, 100654, 112804, 126299,
     141136, 157564, 175586, 195491] := rfl

private lemma partRow_20 : partRow 20 =
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
     627, 791, 1000, 1251, 1568, 1946, 2417, 2980, 3673, 4498, 5507, 6703, 8154, 9871,
     11937, 14375, 17293, 20722, 24803, 29588, 35251, 41869, 49668, 58754, 69414, 81801,
     96271, 113039, 132559, 155112, 181274, 211428, 246288, 286364, 332557, 385528,
     446405, 516054, 595872, 686983, 791131] := by
  rw [show (20 : ℕ) = 10 + 10 from rfl, partRow_add_10, partRow_10]; rfl

private lemma partRow_30 : partRow 30 =
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
     627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6841, 8347, 10139,
     12303, 14871, 17958, 21607, 25970, 31118, 37241, 44444, 52979, 62989, 74802, 88626,
     104874, 123839, 146061, 171928, 202139, 237229, 278083, 325423, 380392, 443938,
     517527, 602422, 700478, 813360, 943442] := by
  rw [show (30 : ℕ) = 20 + 10 from rfl, partRow_add_10, partRow_20]; rfl

private lemma partRow_40 : partRow 40 =
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
     627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143,
     12310, 14883, 17977, 21637, 26015, 31185, 37338, 44582, 53172, 63257, 75168, 89122,
     105539, 124724, 147228, 173458, 204129, 239804, 281394, 329659, 385782, 450768,
     526139, 613239, 714008, 830223, 964380] := by
  rw [show (40 : ℕ) = 30 + 10 from rfl, partRow_add_10, partRow_30]; rfl

private lemma partRow_50 : partRow 50 =
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
     627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143,
     12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134,
     105558, 124754, 147273, 173525, 204226, 239942, 281587, 329927, 386148, 451264,
     526804, 614124, 715175, 831753, 966370] := by
  rw [show (50 : ℕ) = 40 + 10 from rfl, partRow_add_10, partRow_40]; rfl

private lemma partitionCount_60 : partitionCount 60 = 966467 := by
  rw [← partCountMax_self 60]
  have ⟨hlen, hget⟩ := partRow_spec 60
  have hlt : 60 < (partRow 60).length := by omega
  rw [← hget 60 hlt]
  have hval : (partRow 60).getD 60 0 = 966467 := by
    rw [show (60 : ℕ) = 50 + 10 from rfl, partRow_add_10, partRow_50]; rfl
  rwa [List.getD_eq_getElem _ _ hlt] at hval

private lemma partitionDigits_60_1 : partitionDigits 60 1 = 6 := by
  unfold partitionDigits
  rw [pow_one, partitionCount_60]
  decide

private lemma predictedDigits_60_1_gt_6 : (6 : ℤ) < predictedDigits 60 1 := by
  unfold predictedDigits
  rw [Int.lt_ceil]
  have hlog10_pos : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog10_pos]
  push_cast
  have hsqrt40 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 60 = Real.sqrt 40 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  have hsqrt40_gt : (6.3245 : ℝ) < Real.sqrt 40 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hlhs : (19.86 : ℝ) < Real.pi * Real.sqrt (2 / 3) * Real.sqrt 60 ^ 1 := by
    rw [pow_one, mul_assoc, hsqrt40]
    nlinarith
  have hexp_1986 : (416000000 : ℝ) < Real.exp 19.86 := by
    have hsplit : (19.86 : ℝ) = (20 : ℕ) * (1 : ℝ) + (-0.14 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, Real.exp_nat_mul]
    have he1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he20 : (2.71828 : ℝ) ^ 20 < Real.exp 1 ^ 20 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hneg : (0.86 : ℝ) ≤ Real.exp (-0.14) := by
      linarith [Real.add_one_le_exp (-0.14 : ℝ)]
    have hnum : (416000000 : ℝ) < (2.71828 : ℝ) ^ 20 * 0.86 := by norm_num
    have hmul : (2.71828 : ℝ) ^ 20 * 0.86 < Real.exp 1 ^ 20 * Real.exp (-0.14) := by
      have hpos : (0 : ℝ) < Real.exp 1 ^ 20 := by positivity
      nlinarith
    linarith
  have hsqrt48 : (60000000 : ℝ) * Real.sqrt 48 < 416000000 := by
    have h48 : Real.sqrt 48 < 104 / 15 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hexp_rhs :
      Real.exp (6 * Real.log 10 + Real.log 48 / 2 + Real.log 60) =
        60000000 * Real.sqrt 48 := by
    rw [Real.exp_add, Real.exp_add]
    have h1 : Real.exp (6 * Real.log 10) = 10 ^ 6 := by
      have h6 : (6 : ℝ) * Real.log 10 = (6 : ℕ) * Real.log 10 := by norm_num
      rw [h6, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h2 : Real.exp (Real.log 48 / 2) = Real.sqrt 48 := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (Real.exp_pos _).le]
      rw [← Real.exp_add]
      have : Real.log 48 / 2 + Real.log 48 / 2 = Real.log 48 := by ring
      rw [this, Real.exp_log (by norm_num)]
    have h3 : Real.exp (Real.log 60) = 60 := Real.exp_log (by norm_num)
    rw [h1, h2, h3]
    ring
  have hrhs : 6 * Real.log 10 + Real.log 48 / 2 + Real.log 60 < 19.86 := by
    rw [← Real.exp_lt_exp, hexp_rhs]
    linarith
  linarith

end OMA.S_oeis_a248736.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a248736.main) := by
  intro hmain
  have h60 := hmain 60 1 (by norm_num)
  rw [OMA.S_oeis_a248736.Disproof.partitionDigits_60_1] at h60
  have hgt := OMA.S_oeis_a248736.Disproof.predictedDigits_60_1_gt_6
  omega
