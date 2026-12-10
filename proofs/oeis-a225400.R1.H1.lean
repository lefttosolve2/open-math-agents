import OMAReductions.R_oeis_a225400_R1

/-!
OEIS A225400, the bounded surjectivity step. The OEIS b-file supplies witnesses
through 45. For larger counts we searched for consecutive integers whose
product has many small prime factors. No minimality of a witness is needed.
The finite existence result also follows from the previously published
OEIS A076983 table of Amiram Eldar and Ray Chandler (indices through 155),
which counts both 1 and the triangular number itself. This submission
provides a Lean verification, without claiming a new mathematical result.

If T(k) divides T(m), both k and k+1 divide m(m+1). Exactly one is odd,
so enumerating divisors of the odd part recovers every possible k.
Credit: @TaifengYi. Prepared with OpenAI Codex.
-/

namespace A225400Certificate
open OMA.S_oeis_a225400

private def modulus : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * modulus t

private def keep (m k : ℕ) : Bool :=
  1 < k && k < m && (m*(m+1)) % (k*(k+1)) == 0

private theorem twiceTri (j : ℕ) : 2 * tri j = j * (j+1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one j)

private theorem keep_iff (m k : ℕ) :
    keep m k = true ↔ 1 < k ∧ k < m ∧ tri k ∣ tri m := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  rw [← twiceTri m,← twiceTri k,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
  tauto

private def hits (m k : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [k,k-1].filter (keep m)
  | (p,e) :: rest => (List.range (e+1)).flatMap fun i => hits m (k * p^i) rest

private theorem sound {m k z : ℕ} {ps : List (ℕ × ℕ)}
    (h : z ∈ hits m k ps) : keep m z = true := by
  induction ps generalizing k with
  | nil => exact (List.mem_filter.mp h).2
  | cons pe ps ih =>
    obtain ⟨p,e⟩ := pe
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact ih hi

private theorem complete (m : ℕ) (ps : List (ℕ × ℕ))
    (hp : ∀ pe ∈ ps, Nat.Prime pe.1) (k d z : ℕ) (hd : d ∣ modulus ps)
    (hz : z = k*d ∨ z+1 = k*d) (hk : keep m z = true) : z ∈ hits m k ps := by
  induction ps generalizing k d with
  | nil =>
    have : d = 1 := Nat.dvd_one.mp hd
    subst d
    apply List.mem_filter.mpr
    exact ⟨by simp only [Nat.mul_one] at hz; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,hk⟩
  | cons pe ps ih =>
    obtain ⟨p,e⟩ := pe
    have hpr : p.Prime := hp (p,e) (by simp)
    obtain ⟨v,w,hv,hw,rfl⟩ := dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hpr).mp hv
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr (by omega),?_⟩
    exact ih (fun pe hpe => hp pe (by simp [hpe])) (k*p^i) w hw (by simpa [Nat.mul_assoc] using hz)

private theorem countHits (m e : ℕ) (ps : List (ℕ × ℕ))
    (hp : ∀ pe ∈ ps, Nat.Prime pe.1) (hm : 2^e*modulus ps = m*(m+1)) :
    A225399 m = (hits m 1 ps).toFinset.card := by
  unfold A225399
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_Ioo,List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1,h2⟩,h⟩
    have hd : k*(k+1) ∣ 2^e * modulus ps := by
      rw [hm, ← twiceTri k, ← twiceTri m]
      exact Nat.mul_dvd_mul_left 2 h
    have oddDiv (d : ℕ) (odd : Odd d) (div : d ∣ k*(k+1)) : d ∣ modulus ps :=
      (Nat.coprime_two_right.mpr odd).pow_right e |>.dvd_of_dvd_mul_left (div.trans hd)
    have hk := (keep_iff m k).mpr ⟨h1,h2,h⟩
    rcases Nat.even_or_odd k with ev | odd
    · exact complete m ps hp 1 (k+1) k (oddDiv _ (by obtain ⟨t,ht⟩ := ev; exact ⟨t,by omega⟩) (dvd_mul_left _ _)) (by simp) hk
    · exact complete m ps hp 1 k k (oddDiv _ odd (dvd_mul_right _ _)) (by simp) hk
  · intro h
    obtain ⟨h1,h2,h3⟩ := (keep_iff m k).mp (sound h)
    exact ⟨⟨h1,h2⟩,h3⟩


private theorem certify (n m e : ℕ) (ps : List (ℕ × ℕ))
    (hp : ps.all (fun pe => decide (Nat.Prime pe.1)) = true)
    (hm : 2^e*modulus ps = m*(m+1)) (hc : (hits m 1 ps).toFinset.card = n) :
    ∃ m, A225399 m = n := by
  refine ⟨m, (countHits m e ps ?_ hm).trans hc⟩
  intro pe hpe
  exact of_decide_eq_true (List.all_eq_true.mp hp pe hpe)



private theorem checkedCard {m n : ℕ} {ps : List (ℕ × ℕ)} {L : List ℕ}
    (h : hits m 1 ps = L) (hc : L.toFinset.card = n) : (hits m 1 ps).toFinset.card = n :=
  (congrArg (fun x : List ℕ => x.toFinset.card) h).trans hc

private theorem prime3 : decide (Nat.Prime 3) = true := decide_eq_true (by norm_num1)
private theorem prime5 : decide (Nat.Prime 5) = true := decide_eq_true (by norm_num1)
private theorem prime7 : decide (Nat.Prime 7) = true := decide_eq_true (by norm_num1)
private theorem prime11 : decide (Nat.Prime 11) = true := decide_eq_true (by norm_num1)
private theorem prime13 : decide (Nat.Prime 13) = true := decide_eq_true (by norm_num1)
private theorem prime17 : decide (Nat.Prime 17) = true := decide_eq_true (by norm_num1)
private theorem prime19 : decide (Nat.Prime 19) = true := decide_eq_true (by norm_num1)
private theorem prime23 : decide (Nat.Prime 23) = true := decide_eq_true (by norm_num1)
private theorem prime29 : decide (Nat.Prime 29) = true := decide_eq_true (by norm_num1)
private theorem prime31 : decide (Nat.Prime 31) = true := decide_eq_true (by norm_num1)
private theorem prime37 : decide (Nat.Prime 37) = true := decide_eq_true (by norm_num1)
private theorem prime41 : decide (Nat.Prime 41) = true := decide_eq_true (by norm_num1)
private theorem prime43 : decide (Nat.Prime 43) = true := decide_eq_true (by norm_num1)
private theorem prime47 : decide (Nat.Prime 47) = true := decide_eq_true (by norm_num1)
private theorem prime53 : decide (Nat.Prime 53) = true := decide_eq_true (by norm_num1)
private theorem prime59 : decide (Nat.Prime 59) = true := decide_eq_true (by norm_num1)
private theorem prime61 : decide (Nat.Prime 61) = true := decide_eq_true (by norm_num1)
private theorem prime67 : decide (Nat.Prime 67) = true := decide_eq_true (by norm_num1)
private theorem prime71 : decide (Nat.Prime 71) = true := decide_eq_true (by norm_num1)
private theorem prime79 : decide (Nat.Prime 79) = true := decide_eq_true (by norm_num1)
private theorem prime83 : decide (Nat.Prime 83) = true := decide_eq_true (by norm_num1)
private theorem prime89 : decide (Nat.Prime 89) = true := decide_eq_true (by norm_num1)
private theorem prime97 : decide (Nat.Prime 97) = true := decide_eq_true (by norm_num1)
private theorem prime101 : decide (Nat.Prime 101) = true := decide_eq_true (by norm_num1)
private theorem prime103 : decide (Nat.Prime 103) = true := decide_eq_true (by norm_num1)
private theorem prime107 : decide (Nat.Prime 107) = true := decide_eq_true (by norm_num1)
private theorem prime109 : decide (Nat.Prime 109) = true := decide_eq_true (by norm_num1)
private theorem prime113 : decide (Nat.Prime 113) = true := decide_eq_true (by norm_num1)
private theorem prime127 : decide (Nat.Prime 127) = true := decide_eq_true (by norm_num1)
private theorem prime131 : decide (Nat.Prime 131) = true := decide_eq_true (by norm_num1)
private theorem prime151 : decide (Nat.Prime 151) = true := decide_eq_true (by norm_num1)
private theorem prime157 : decide (Nat.Prime 157) = true := decide_eq_true (by norm_num1)
private theorem prime167 : decide (Nat.Prime 167) = true := decide_eq_true (by norm_num1)
private theorem prime211 : decide (Nat.Prime 211) = true := decide_eq_true (by norm_num1)
private theorem prime227 : decide (Nat.Prime 227) = true := decide_eq_true (by norm_num1)
private theorem prime239 : decide (Nat.Prime 239) = true := decide_eq_true (by norm_num1)
private theorem prime241 : decide (Nat.Prime 241) = true := decide_eq_true (by norm_num1)
private theorem prime283 : decide (Nat.Prime 283) = true := decide_eq_true (by norm_num1)
private theorem prime373 : decide (Nat.Prime 373) = true := decide_eq_true (by norm_num1)
private theorem prime503 : decide (Nat.Prime 503) = true := decide_eq_true (by norm_num1)
private theorem prime523 : decide (Nat.Prime 523) = true := decide_eq_true (by norm_num1)
private theorem prime1021 : decide (Nat.Prime 1021) = true := decide_eq_true (by norm_num1)
private theorem prime2027 : decide (Nat.Prime 2027) = true := decide_eq_true (by norm_num1)
private theorem prime3347 : decide (Nat.Prime 3347) = true := decide_eq_true (by norm_num1)
private theorem prime5323 : decide (Nat.Prime 5323) = true := decide_eq_true (by norm_num1)
private theorem prime5437 : decide (Nat.Prime 5437) = true := decide_eq_true (by norm_num1)
private theorem prime7253 : decide (Nat.Prime 7253) = true := decide_eq_true (by norm_num1)
private theorem prime7853 : decide (Nat.Prime 7853) = true := decide_eq_true (by norm_num1)
private theorem prime9157 : decide (Nat.Prime 9157) = true := decide_eq_true (by norm_num1)
private theorem prime9421 : decide (Nat.Prime 9421) = true := decide_eq_true (by norm_num1)
private theorem prime9601 : decide (Nat.Prime 9601) = true := decide_eq_true (by norm_num1)
private theorem prime9829 : decide (Nat.Prime 9829) = true := decide_eq_true (by norm_num1)
private theorem prime10667 : decide (Nat.Prime 10667) = true := decide_eq_true (by norm_num1)
private theorem prime10949 : decide (Nat.Prime 10949) = true := decide_eq_true (by norm_num1)
private theorem prime15083 : decide (Nat.Prime 15083) = true := decide_eq_true (by norm_num1)
private theorem prime17959 : decide (Nat.Prime 17959) = true := decide_eq_true (by norm_num1)
private theorem prime20747 : decide (Nat.Prime 20747) = true := decide_eq_true (by norm_num1)
private theorem prime22073 : decide (Nat.Prime 22073) = true := decide_eq_true (by norm_num1)
private theorem prime22621 : decide (Nat.Prime 22621) = true := decide_eq_true (by norm_num1)
private theorem prime24151 : decide (Nat.Prime 24151) = true := decide_eq_true (by norm_num1)
private theorem prime29123 : decide (Nat.Prime 29123) = true := decide_eq_true (by norm_num1)
private theorem prime29741 : decide (Nat.Prime 29741) = true := decide_eq_true (by norm_num1)
private theorem prime32029 : decide (Nat.Prime 32029) = true := decide_eq_true (by norm_num1)
private theorem prime47459 : decide (Nat.Prime 47459) = true := decide_eq_true (by norm_num1)
private theorem prime55511 : decide (Nat.Prime 55511) = true := decide_eq_true (by norm_num1)
private theorem prime56473 : decide (Nat.Prime 56473) = true := decide_eq_true (by norm_num1)
private theorem prime60317 : decide (Nat.Prime 60317) = true := decide_eq_true (by norm_num1)
private theorem prime61843 : decide (Nat.Prime 61843) = true := decide_eq_true (by norm_num1)
private theorem prime75521 : decide (Nat.Prime 75521) = true := decide_eq_true (by norm_num1)
private theorem prime93481 : decide (Nat.Prime 93481) = true := decide_eq_true (by norm_num1)

private theorem pairHits (m k p : ℕ) (ps : List (ℕ × ℕ)) (A B : List ℕ)
    (hA : hits m k ps = A) (hB : hits m (k*p) ps = B) :
    hits m k ((p,1)::ps) = A ++ B := by
  change hits m (k*p^0) ps ++ (hits m (k*p^1) ps ++ []) = _
  simp [hA,hB]

private theorem found0 : ∃ m, A225399 m = 0 := ⟨0, by decide⟩

private theorem b1_r : hits 3 1 [(3,1)] = [2] := by decide +kernel
private theorem found1 : ∃ m, A225399 m = 1 := by
  apply certify 1 3 2 [(3,1)]
  · simp only [List.all_cons,List.all_nil,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b1_r (by decide +kernel)

private theorem b2_r : hits 8 1 [(3,2)] = [3,2] := by decide +kernel
private theorem found2 : ∃ m, A225399 m = 2 := by
  apply certify 2 8 3 [(3,2)]
  · simp only [List.all_cons,List.all_nil,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b2_r (by decide +kernel)

private theorem b3_r : hits 14 1 [(7,1),(5,1),(3,1)] = [2,5,6] := by decide +kernel
private theorem found3 : ∃ m, A225399 m = 3 := by
  apply certify 3 14 1 [(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b3_r (by decide +kernel)

private theorem b4_r : hits 15 1 [(5,1),(3,1)] = [3,2,5,4] := by decide +kernel
private theorem found4 : ∃ m, A225399 m = 4 := by
  apply certify 4 15 4 [(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b4_r (by decide +kernel)

private theorem b5_r : hits 39 1 [(13,1),(5,1),(3,1)] = [3,2,5,4,12] := by decide +kernel
private theorem found5 : ∃ m, A225399 m = 5 := by
  apply certify 5 39 3 [(13,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime13,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b5_r (by decide +kernel)

private theorem b6_r : hits 20 1 [(7,1),(5,1),(3,1)] = [3,2,5,4,14,6] := by decide +kernel
private theorem found6 : ∃ m, A225399 m = 6 := by
  apply certify 6 20 2 [(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b6_r (by decide +kernel)

private theorem b7_r : hits 44 1 [(11,1),(5,1),(3,2)] = [3,2,9,5,4,11,10] := by decide +kernel
private theorem found7 : ∃ m, A225399 m = 7 := by
  apply certify 7 44 2 [(11,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime11,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b7_r (by decide +kernel)

private theorem b8_r : hits 35 1 [(7,1),(5,1),(3,2)] = [3,2,9,5,4,14,6,20] := by decide +kernel
private theorem found8 : ∃ m, A225399 m = 8 := by
  apply certify 8 35 2 [(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b8_r (by decide +kernel)

private theorem b9_r : hits 195 1 [(13,1),(5,1),(3,1),(7,2)] = [6,3,2,20,5,4,14,13,12] := by decide +kernel
private theorem found9 : ∃ m, A225399 m = 9 := by
  apply certify 9 195 2 [(13,1),(5,1),(3,1),(7,2)]
  · simp only [List.all_cons,List.all_nil,prime13,prime5,prime3,prime7,Bool.and_true]
  · decide +kernel
  · exact checkedCard b9_r (by decide +kernel)

private theorem b10_r : hits 119 1 [(17,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,20,34,84] := by decide +kernel
private theorem found10 : ∃ m, A225399 m = 10 := by
  apply certify 10 119 3 [(17,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime17,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b10_r (by decide +kernel)

private theorem b11_r : hits 104 1 [(13,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,20,13,12,39] := by decide +kernel
private theorem found11 : ∃ m, A225399 m = 11 := by
  apply certify 11 104 3 [(13,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b11_r (by decide +kernel)

private theorem b12_r : hits 594 1 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [2,9,5,14,6,21,34,10,33,54,17,153] := by decide +kernel
private theorem found12 : ∃ m, A225399 m = 12 := by
  apply certify 12 594 1 [(17,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime17,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b12_r (by decide +kernel)

private theorem b13_r : hits 224 1 [(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,24,7,6,20,35] := by decide +kernel
private theorem found13 : ∃ m, A225399 m = 13 := by
  apply certify 13 224 5 [(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b13_r (by decide +kernel)

private theorem b14_r : hits 384 1 [(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,11,10,32,55] := by decide +kernel
private theorem found14 : ∃ m, A225399 m = 14 := by
  apply certify 14 384 7 [(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b14_r (by decide +kernel)

private theorem b15_r : hits 455 1 [(19,1),(13,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,20,104,13,12,39,38,19,56] := by decide +kernel
private theorem found15 : ∃ m, A225399 m = 15 := by
  apply certify 15 455 3 [(19,1),(13,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime19,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b15_r (by decide +kernel)

private theorem b16_r : hits 539 1 [(11,1),(5,1),(7,2),(3,3)] = [3,2,9,27,6,21,20,5,4,14,44,35,11,10,98,54] := by decide +kernel
private theorem found16 : ∃ m, A225399 m = 16 := by
  apply certify 16 539 2 [(11,1),(5,1),(7,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime11,prime5,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b16_r (by decide +kernel)

private theorem b17_r : hits 440 1 [(11,1),(5,1),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,5,4,14,44,35,11,10,98,55] := by decide +kernel
private theorem found17 : ∃ m, A225399 m = 17 := by
  apply certify 17 440 3 [(11,1),(5,1),(7,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime11,prime5,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b17_r (by decide +kernel)

private theorem b18_r : hits 560 1 [(17,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,11,10,33,55,16,84,119] := by decide +kernel
private theorem found18 : ∃ m, A225399 m = 18 := by
  apply certify 18 560 4 [(17,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime17,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b18_r (by decide +kernel)

private theorem b19_r : hits 3080 1 [(79,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,21,20,104,11,10,55,77,13,12,39,65,78] := by decide +kernel
private theorem found19 : ∃ m, A225399 m = 19 := by
  apply certify 19 3080 3 [(79,1),(13,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime79,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b19_r (by decide +kernel)

private theorem b20_r : hits 2184 1 [(23,1),(19,1),(13,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,20,104,13,12,39,38,91,455,19,56,23,69,114] := by decide +kernel
private theorem found20 : ∃ m, A225399 m = 20 := by
  apply certify 20 2184 3 [(23,1),(19,1),(13,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime23,prime19,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b20_r (by decide +kernel)

private theorem b21_r : hits 1539 1 [(19,1),(11,1),(7,1),(5,1),(3,4)] = [3,2,9,27,5,4,14,44,6,21,20,189,35,11,10,54,76,19,18,132,209] := by decide +kernel
private theorem found21 : ∃ m, A225399 m = 21 := by
  apply certify 21 1539 2 [(19,1),(11,1),(7,1),(5,1),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime19,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b21_r (by decide +kernel)

private theorem b22_r : hits 2015 1 [(31,1),(13,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,7,6,20,62,35,104,13,12,39,90,31,30,279,155] := by decide +kernel
private theorem found22 : ∃ m, A225399 m = 22 := by
  apply certify 22 2015 5 [(31,1),(13,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime31,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b22_r (by decide +kernel)

private theorem b23_r : hits 2639 1 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,104,11,10,55,77,231,13,12,39,65,29,28,87] := by decide +kernel
private theorem found23 : ∃ m, A225399 m = 23 := by
  apply certify 23 2639 4 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime29,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b23_r (by decide +kernel)

private theorem b24_r : hits 5264 1 [(47,1),(13,1),(7,1),(5,1),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,7,6,20,188,35,104,13,12,39,90,47,140,234] := by decide +kernel
private theorem found24 : ∃ m, A225399 m = 24 := by
  apply certify 24 5264 4 [(47,1),(13,1),(7,1),(5,1),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime47,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b24_r (by decide +kernel)

private theorem b25_r : hits 4199 1 [(19,1),(17,1),(13,1),(7,1),(3,1),(5,2)] = [5,4,25,24,3,2,14,75,7,6,34,20,104,13,12,39,38,455,84,51,50,119,19,475,56] := by decide +kernel
private theorem found25 : ∃ m, A225399 m = 25 := by
  apply certify 25 4199 3 [(19,1),(17,1),(13,1),(7,1),(3,1),(5,2)]
  · simp only [List.all_cons,List.all_nil,prime19,prime17,prime13,prime7,prime3,prime5,Bool.and_true]
  · decide +kernel
  · exact checkedCard b25_r (by decide +kernel)

private theorem b26_r0x : hits 15399 1 [(29,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,14,44,24,7,6,21,20,35,174,11,10,99,55,825,231,29,28,87] := by decide +kernel
private theorem b26_r1x : hits 15399 59 [(29,1),(11,1),(7,1),(5,2),(3,2)] = [59,58] := by decide +kernel
private theorem b26_r : hits 15399 1 [(59,1),(29,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,14,44,24,7,6,21,20,35,174,11,10,99,55,825,231,29,28,87,59,58] := pairHits 15399 1 59 [(29,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,14,44,24,7,6,21,20,35,174,11,10,99,55,825,231,29,28,87] [59,58] b26_r0x b26_r1x
private theorem found26 : ∃ m, A225399 m = 26 := by
  apply certify 26 15399 3 [(59,1),(29,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime59,prime29,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b26_r (by decide +kernel)

private theorem b27_r0x : hits 13299 1 [(19,1),(13,1),(11,1),(7,1),(3,1),(5,2)] = [5,4,25,3,2,14,75,6,21,20,11,10,77,76,13,12,65,38,1364,19,285,132,209] := by decide +kernel
private theorem b27_r1x : hits 13299 31 [(19,1),(13,1),(11,1),(7,1),(3,1),(5,2)] = [30,155,154,650] := by decide +kernel
private theorem b27_r : hits 13299 1 [(31,1),(19,1),(13,1),(11,1),(7,1),(3,1),(5,2)] = [5,4,25,3,2,14,75,6,21,20,11,10,77,76,13,12,65,38,1364,19,285,132,209,30,155,154,650] := pairHits 13299 1 31 [(19,1),(13,1),(11,1),(7,1),(3,1),(5,2)] [5,4,25,3,2,14,75,6,21,20,11,10,77,76,13,12,65,38,1364,19,285,132,209] [30,155,154,650] b27_r0x b27_r1x
private theorem found27 : ∃ m, A225399 m = 27 := by
  apply certify 27 13299 2 [(31,1),(19,1),(13,1),(11,1),(7,1),(3,1),(5,2)]
  · simp only [List.all_cons,List.all_nil,prime31,prime19,prime13,prime11,prime7,prime3,prime5,Bool.and_true]
  · decide +kernel
  · exact checkedCard b27_r (by decide +kernel)

private theorem b28_r0x : hits 8855 1 [(23,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,14,45,44,7,6,21,20,35,11,10,55,54,164,230,23,22,69,252] := by decide +kernel
private theorem b28_r1x : hits 8855 41 [(23,1),(11,1),(7,1),(5,1),(3,3)] = [41,40,615] := by decide +kernel
private theorem b28_r : hits 8855 1 [(41,1),(23,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,14,45,44,7,6,21,20,35,11,10,55,54,164,230,23,22,69,252,41,40,615] := pairHits 8855 1 41 [(23,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,5,4,14,45,44,7,6,21,20,35,11,10,55,54,164,230,23,22,69,252] [41,40,615] b28_r0x b28_r1x
private theorem found28 : ∃ m, A225399 m = 28 := by
  apply certify 28 8855 3 [(41,1),(23,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime41,prime23,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b28_r (by decide +kernel)

private theorem b29_r0x : hits 23919 1 [(23,1),(17,1),(13,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,20,34,104,13,12,39,91,272,16,51,84,119,1104,23,69,68,804,390] := by decide +kernel
private theorem b29_r1x : hits 23919 67 [(23,1),(17,1),(13,1),(7,1),(5,1),(3,1)] = [67,335,2345] := by decide +kernel
private theorem b29_r : hits 23919 1 [(67,1),(23,1),(17,1),(13,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,20,34,104,13,12,39,91,272,16,51,84,119,1104,23,69,68,804,390,67,335,2345] := pairHits 23919 1 67 [(23,1),(17,1),(13,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,20,34,104,13,12,39,91,272,16,51,84,119,1104,23,69,68,804,390] [67,335,2345] b29_r0x b29_r1x
private theorem found29 : ∃ m, A225399 m = 29 := by
  apply certify 29 23919 4 [(67,1),(23,1),(17,1),(13,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime67,prime23,prime17,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b29_r (by decide +kernel)

private theorem b30_r : hits 2079 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,35,104,11,10,32,55,54,77,13,12,39,351,65,90,143] := by decide +kernel
private theorem found30 : ∃ m, A225399 m = 30 := by
  apply certify 30 2079 5 [(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b30_r (by decide +kernel)

private theorem b31_r0x : hits 30744 1 [(43,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,14,44,7,6,21,20,35,104,11,10,55,77,13,12,39,65,90,429,43,42,129] := by decide +kernel
private theorem b31_r1x : hits 30744 61 [(43,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [60,182,3354,792] := by decide +kernel
private theorem b31_r : hits 30744 1 [(61,1),(43,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,14,44,7,6,21,20,35,104,11,10,55,77,13,12,39,65,90,429,43,42,129,60,182,3354,792] := pairHits 30744 1 61 [(43,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,14,44,7,6,21,20,35,104,11,10,55,77,13,12,39,65,90,429,43,42,129] [60,182,3354,792] b31_r0x b31_r1x
private theorem found31 : ∃ m, A225399 m = 31 := by
  apply certify 31 30744 3 [(61,1),(43,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime61,prime43,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b31_r (by decide +kernel)

private theorem b32_r0x : hits 43680 1 [(7,1),(5,1),(3,1),(19,2),(11,2)] = [11,10,120,19,209,208,3,2,32,363,56,5,4,55,95,15,14,285,7,6,77,76,132,21,20,104] := by decide +kernel
private theorem b32_r1x : hits 43680 13 [(7,1),(5,1),(3,1),(19,2),(11,2)] = [13,12,39,38,65,455] := by decide +kernel
private theorem b32_r : hits 43680 1 [(13,1),(7,1),(5,1),(3,1),(19,2),(11,2)] = [11,10,120,19,209,208,3,2,32,363,56,5,4,55,95,15,14,285,7,6,77,76,132,21,20,104,13,12,39,38,65,455] := pairHits 43680 1 13 [(7,1),(5,1),(3,1),(19,2),(11,2)] [11,10,120,19,209,208,3,2,32,363,56,5,4,55,95,15,14,285,7,6,77,76,132,21,20,104] [13,12,39,38,65,455] b32_r0x b32_r1x
private theorem found32 : ∃ m, A225399 m = 32 := by
  apply certify 32 43680 5 [(13,1),(7,1),(5,1),(3,1),(19,2),(11,2)]
  · simp only [List.all_cons,List.all_nil,prime13,prime7,prime5,prime3,prime19,prime11,Bool.and_true]
  · decide +kernel
  · exact checkedCard b32_r (by decide +kernel)

private theorem b33_r0x : hits 36575 1 [(19,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,35,175,11,10,32,99,55,76,19,18,56,95,132,399,209] := by decide +kernel
private theorem b33_r1x : hits 36575 127 [(19,1),(11,1),(7,1),(5,2),(3,2)] = [126,380] := by decide +kernel
private theorem b33_r : hits 36575 1 [(127,1),(19,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,35,175,11,10,32,99,55,76,19,18,56,95,132,399,209,126,380] := pairHits 36575 1 127 [(19,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,35,175,11,10,32,99,55,76,19,18,56,95,132,399,209] [126,380] b33_r0x b33_r1x
private theorem found33 : ∃ m, A225399 m = 33 := by
  apply certify 33 36575 5 [(127,1),(19,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime127,prime19,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b33_r (by decide +kernel)

private theorem b34_r : hits 14399 1 [(17,1),(7,1),(11,2),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,224,11,10,33,32,99,55,120,1088,7,6,21,20,63,35,34,175,17,16,50,153,84,560,119] := by decide +kernel
private theorem found34 : ∃ m, A225399 m = 34 := by
  apply certify 34 14399 6 [(17,1),(7,1),(11,2),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime17,prime7,prime11,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b34_r (by decide +kernel)

private theorem b35_r : hits 5984 1 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,35,34,11,10,33,32,55,76,17,16,153,152,84,119,560,19,18,56,170,95,132,209] := by decide +kernel
private theorem found35 : ∃ m, A225399 m = 35 := by
  apply certify 35 5984 5 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime19,prime17,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b35_r (by decide +kernel)

private theorem b36_r0x0x : hits 58695 1 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,21,20,104,11,10,55,77,231,230,13,12,39,65,91,429,23,22,69,115,344] := by decide +kernel
private theorem b36_r0x1x : hits 58695 29 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [29,28,87,86,2001] := by decide +kernel
private theorem b36_r0x : hits 58695 1 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,21,20,104,11,10,55,77,231,230,13,12,39,65,91,429,23,22,69,115,344,29,28,87,86,2001] := pairHits 58695 1 29 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,14,7,6,21,20,104,11,10,55,77,231,230,13,12,39,65,91,429,23,22,69,115,344] [29,28,87,86,2001] b36_r0x0x b36_r0x1x
private theorem b36_r1x0x : hits 58695 43 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [43,42,129,644] := by decide +kernel
private theorem b36_r1x1x : hits 58695 1247 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [] := by decide +kernel
private theorem b36_r1x : hits 58695 43 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [43,42,129,644] := pairHits 58695 43 29 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [43,42,129,644] [] b36_r1x0x b36_r1x1x
private theorem b36_r : hits 58695 1 [(43,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,14,7,6,21,20,104,11,10,55,77,231,230,13,12,39,65,91,429,23,22,69,115,344,29,28,87,86,2001,43,42,129,644] := pairHits 58695 1 43 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,14,7,6,21,20,104,11,10,55,77,231,230,13,12,39,65,91,429,23,22,69,115,344,29,28,87,86,2001] [43,42,129,644] b36_r0x b36_r1x
private theorem found36 : ∃ m, A225399 m = 36 := by
  apply certify 36 58695 3 [(43,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime43,prime29,prime23,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b36_r (by decide +kernel)

private theorem b37_r0x0x : hits 113399 1 [(7,1),(13,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,675,13,12,39,350,65,324,168,7,6,21,20,35,104,90] := by decide +kernel
private theorem b37_r0x1x : hits 113399 11 [(7,1),(13,2),(5,2),(3,4)] = [11,10,99,55,54,77] := by decide +kernel
private theorem b37_r0x : hits 113399 1 [(11,1),(7,1),(13,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,675,13,12,39,350,65,324,168,7,6,21,20,35,104,90,11,10,99,55,54,77] := pairHits 113399 1 11 [(7,1),(13,2),(5,2),(3,4)] [3,2,9,8,27,26,5,4,14,44,25,24,675,13,12,39,350,65,324,168,7,6,21,20,35,104,90] [11,10,99,55,54,77] b37_r0x0x b37_r0x1x
private theorem b37_r1x0x : hits 113399 61 [(7,1),(13,2),(5,2),(3,4)] = [60,182,549,792] := by decide +kernel
private theorem b37_r1x1x : hits 113399 671 [(7,1),(13,2),(5,2),(3,4)] = [] := by decide +kernel
private theorem b37_r1x : hits 113399 61 [(11,1),(7,1),(13,2),(5,2),(3,4)] = [60,182,549,792] := pairHits 113399 61 11 [(7,1),(13,2),(5,2),(3,4)] [60,182,549,792] [] b37_r1x0x b37_r1x1x
private theorem b37_r : hits 113399 1 [(61,1),(11,1),(7,1),(13,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,675,13,12,39,350,65,324,168,7,6,21,20,35,104,90,11,10,99,55,54,77,60,182,549,792] := pairHits 113399 1 61 [(11,1),(7,1),(13,2),(5,2),(3,4)] [3,2,9,8,27,26,5,4,14,44,25,24,675,13,12,39,350,65,324,168,7,6,21,20,35,104,90,11,10,99,55,54,77] [60,182,549,792] b37_r0x b37_r1x
private theorem found37 : ∃ m, A225399 m = 37 := by
  apply certify 37 113399 3 [(61,1),(11,1),(7,1),(13,2),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime61,prime11,prime7,prime13,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b37_r (by decide +kernel)

private theorem b38_r0x0x : hits 47124 1 [(13,1),(11,1),(7,1),(5,3),(3,2)] = [3,2,9,5,4,14,44,25,125,374,6,21,20,35,34,174,11,10,33,99,77,13,12,116,65,90,714] := by decide +kernel
private theorem b38_r0x1x : hits 47124 17 [(13,1),(11,1),(7,1),(5,3),(3,2)] = [17,51,50,153,84,1275,220] := by decide +kernel
private theorem b38_r0x : hits 47124 1 [(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)] = [3,2,9,5,4,14,44,25,125,374,6,21,20,35,34,174,11,10,33,99,77,13,12,116,65,90,714,17,51,50,153,84,1275,220] := pairHits 47124 1 17 [(13,1),(11,1),(7,1),(5,3),(3,2)] [3,2,9,5,4,14,44,25,125,374,6,21,20,35,34,174,11,10,33,99,77,13,12,116,65,90,714] [17,51,50,153,84,1275,220] b38_r0x0x b38_r0x1x
private theorem b38_r1x0x : hits 47124 29 [(13,1),(11,1),(7,1),(5,3),(3,2)] = [29,28,260,203] := by decide +kernel
private theorem b38_r1x1x : hits 47124 493 [(13,1),(11,1),(7,1),(5,3),(3,2)] = [] := by decide +kernel
private theorem b38_r1x : hits 47124 29 [(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)] = [29,28,260,203] := pairHits 47124 29 17 [(13,1),(11,1),(7,1),(5,3),(3,2)] [29,28,260,203] [] b38_r1x0x b38_r1x1x
private theorem b38_r : hits 47124 1 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)] = [3,2,9,5,4,14,44,25,125,374,6,21,20,35,34,174,11,10,33,99,77,13,12,116,65,90,714,17,51,50,153,84,1275,220,29,28,260,203] := pairHits 47124 1 29 [(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)] [3,2,9,5,4,14,44,25,125,374,6,21,20,35,34,174,11,10,33,99,77,13,12,116,65,90,714,17,51,50,153,84,1275,220] [29,28,260,203] b38_r0x b38_r1x
private theorem found38 : ∃ m, A225399 m = 38 := by
  apply certify 38 47124 2 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime29,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b38_r (by decide +kernel)

private theorem b39_r0x0x : hits 107184 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,55,77,231,13,12,39,65,194,272,714,16,51,84,119,560,220] := by decide +kernel
private theorem b39_r0x1x : hits 107184 29 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [29,28,87,203,2639] := by decide +kernel
private theorem b39_r0x : hits 107184 1 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,55,77,231,13,12,39,65,194,272,714,16,51,84,119,560,220,29,28,87,203,2639] := pairHits 107184 1 29 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,55,77,231,13,12,39,65,194,272,714,16,51,84,119,560,220] [29,28,87,203,2639] b39_r0x0x b39_r0x1x
private theorem b39_r1x0x : hits 107184 97 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [290,1455,679] := by decide +kernel
private theorem b39_r1x1x : hits 107184 2813 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [] := by decide +kernel
private theorem b39_r1x : hits 107184 97 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [290,1455,679] := pairHits 107184 97 29 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [290,1455,679] [] b39_r1x0x b39_r1x1x
private theorem b39_r : hits 107184 1 [(97,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,55,77,231,13,12,39,65,194,272,714,16,51,84,119,560,220,29,28,87,203,2639,290,1455,679] := pairHits 107184 1 97 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,55,77,231,13,12,39,65,194,272,714,16,51,84,119,560,220,29,28,87,203,2639] [290,1455,679] b39_r0x b39_r1x
private theorem found39 : ∃ m, A225399 m = 39 := by
  apply certify 39 107184 4 [(97,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime97,prime29,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b39_r (by decide +kernel)

private theorem b40_r0x : hits 12375 1 [(13,1),(11,1),(7,1),(5,3),(3,2)] = [3,2,9,8,5,4,14,44,25,24,125,374,7,6,21,20,35,34,104,11,10,33,99,55,77,13,12,39,65,90,714,1000] := by decide +kernel
private theorem b40_r1x : hits 12375 17 [(13,1),(11,1),(7,1),(5,3),(3,2)] = [17,51,50,153,84,119,935,220] := by decide +kernel
private theorem b40_r : hits 12375 1 [(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)] = [3,2,9,8,5,4,14,44,25,24,125,374,7,6,21,20,35,34,104,11,10,33,99,55,77,13,12,39,65,90,714,1000,17,51,50,153,84,119,935,220] := pairHits 12375 1 17 [(13,1),(11,1),(7,1),(5,3),(3,2)] [3,2,9,8,5,4,14,44,25,24,125,374,7,6,21,20,35,34,104,11,10,33,99,55,77,13,12,39,65,90,714,1000] [17,51,50,153,84,119,935,220] b40_r0x b40_r1x
private theorem found40 : ∃ m, A225399 m = 40 := by
  apply certify 40 12375 3 [(17,1),(13,1),(11,1),(7,1),(5,3),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b40_r (by decide +kernel)

private theorem b41_r0x0x : hits 78624 1 [(13,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,135,25,24,74,224,125,7,6,20,35,34,104,13,12,39,350,90,272] := by decide +kernel
private theorem b41_r0x1x : hits 78624 17 [(13,1),(7,1),(5,3),(3,3)] = [17,16,51,50,84,119,221] := by decide +kernel
private theorem b41_r0x : hits 78624 1 [(17,1),(13,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,135,25,24,74,224,125,7,6,20,35,34,104,13,12,39,350,90,272,17,16,51,50,84,119,221] := pairHits 78624 1 17 [(13,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,135,25,24,74,224,125,7,6,20,35,34,104,13,12,39,350,90,272] [17,16,51,50,84,119,221] b41_r0x0x b41_r0x1x
private theorem b41_r1x0x : hits 78624 37 [(13,1),(7,1),(5,3),(3,3)] = [36,111,999,259,480] := by decide +kernel
private theorem b41_r1x1x : hits 78624 629 [(13,1),(7,1),(5,3),(3,3)] = [629] := by decide +kernel
private theorem b41_r1x : hits 78624 37 [(17,1),(13,1),(7,1),(5,3),(3,3)] = [36,111,999,259,480,629] := pairHits 78624 37 17 [(13,1),(7,1),(5,3),(3,3)] [36,111,999,259,480] [629] b41_r1x0x b41_r1x1x
private theorem b41_r : hits 78624 1 [(37,1),(17,1),(13,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,135,25,24,74,224,125,7,6,20,35,34,104,13,12,39,350,90,272,17,16,51,50,84,119,221,36,111,999,259,480,629] := pairHits 78624 1 37 [(17,1),(13,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,135,25,24,74,224,125,7,6,20,35,34,104,13,12,39,350,90,272,17,16,51,50,84,119,221] [36,111,999,259,480,629] b41_r0x b41_r1x
private theorem found41 : ∃ m, A225399 m = 41 := by
  apply certify 41 78624 5 [(37,1),(17,1),(13,1),(7,1),(5,3),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime37,prime17,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b41_r (by decide +kernel)

private theorem b42_r0x : hits 98175 1 [(17,1),(13,1),(11,1),(7,1),(3,1),(5,2)] = [5,4,25,24,3,2,15,14,7,6,34,175,21,20,104,11,10,55,33,32,825,77,384,13,12,65,64,39,272,714,16,84,51,50,119,118,560,220] := by decide +kernel
private theorem b42_r1x : hits 98175 59 [(17,1),(13,1),(11,1),(7,1),(3,1),(5,2)] = [59,176,884,649] := by decide +kernel
private theorem b42_r : hits 98175 1 [(59,1),(17,1),(13,1),(11,1),(7,1),(3,1),(5,2)] = [5,4,25,24,3,2,15,14,7,6,34,175,21,20,104,11,10,55,33,32,825,77,384,13,12,65,64,39,272,714,16,84,51,50,119,118,560,220,59,176,884,649] := pairHits 98175 1 59 [(17,1),(13,1),(11,1),(7,1),(3,1),(5,2)] [5,4,25,24,3,2,15,14,7,6,34,175,21,20,104,11,10,55,33,32,825,77,384,13,12,65,64,39,272,714,16,84,51,50,119,118,560,220] [59,176,884,649] b42_r0x b42_r1x
private theorem found42 : ∃ m, A225399 m = 42 := by
  apply certify 42 98175 7 [(59,1),(17,1),(13,1),(11,1),(7,1),(3,1),(5,2)]
  · simp only [List.all_cons,List.all_nil,prime59,prime17,prime13,prime11,prime7,prime3,prime5,Bool.and_true]
  · decide +kernel
  · exact checkedCard b42_r (by decide +kernel)

private theorem b43_r0x0x : hits 73359 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,494,77,76,13,12,39,38,65,90,455,143] := by decide +kernel
private theorem b43_r0x1x : hits 73359 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,285,132,209,208,8645] := by decide +kernel
private theorem b43_r0x : hits 73359 1 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,494,77,76,13,12,39,38,65,90,455,143,19,18,56,285,132,209,208,8645] := pairHits 73359 1 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,494,77,76,13,12,39,38,65,90,455,143] [19,18,56,285,132,209,208,8645] b43_r0x0x b43_r0x1x
private theorem b43_r1x0x : hits 73359 131 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [131,130] := by decide +kernel
private theorem b43_r1x1x : hits 73359 2489 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b43_r1x : hits 73359 131 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [131,130] := pairHits 73359 131 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [131,130] [] b43_r1x0x b43_r1x1x
private theorem b43_r : hits 73359 1 [(131,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,494,77,76,13,12,39,38,65,90,455,143,19,18,56,285,132,209,208,8645,131,130] := pairHits 73359 1 131 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,494,77,76,13,12,39,38,65,90,455,143,19,18,56,285,132,209,208,8645] [131,130] b43_r0x b43_r1x
private theorem found43 : ∃ m, A225399 m = 43 := by
  apply certify 43 73359 4 [(131,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime131,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b43_r (by decide +kernel)

private theorem b44_r0x0x : hits 111320 1 [(19,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,120,5,4,14,45,44,55,54,7,6,21,20,62,189,76,230,35,19,18,56,209,132] := by decide +kernel
private theorem b44_r0x1x : hits 111320 23 [(19,1),(7,1),(5,1),(11,2),(3,3)] = [23,22,69,620,252,759,114,483] := by decide +kernel
private theorem b44_r0x : hits 111320 1 [(23,1),(19,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,120,5,4,14,45,44,55,54,7,6,21,20,62,189,76,230,35,19,18,56,209,132,23,22,69,620,252,759,114,483] := pairHits 111320 1 23 [(19,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,11,10,120,5,4,14,45,44,55,54,7,6,21,20,62,189,76,230,35,19,18,56,209,132] [23,22,69,620,252,759,114,483] b44_r0x0x b44_r0x1x
private theorem b44_r1x0x : hits 111320 31 [(19,1),(7,1),(5,1),(11,2),(3,3)] = [30,92,279,836,341,154,216] := by decide +kernel
private theorem b44_r1x1x : hits 111320 713 [(19,1),(7,1),(5,1),(11,2),(3,3)] = [] := by decide +kernel
private theorem b44_r1x : hits 111320 31 [(23,1),(19,1),(7,1),(5,1),(11,2),(3,3)] = [30,92,279,836,341,154,216] := pairHits 111320 31 23 [(19,1),(7,1),(5,1),(11,2),(3,3)] [30,92,279,836,341,154,216] [] b44_r1x0x b44_r1x1x
private theorem b44_r : hits 111320 1 [(31,1),(23,1),(19,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,120,5,4,14,45,44,55,54,7,6,21,20,62,189,76,230,35,19,18,56,209,132,23,22,69,620,252,759,114,483,30,92,279,836,341,154,216] := pairHits 111320 1 31 [(23,1),(19,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,11,10,120,5,4,14,45,44,55,54,7,6,21,20,62,189,76,230,35,19,18,56,209,132,23,22,69,620,252,759,114,483] [30,92,279,836,341,154,216] b44_r0x b44_r1x
private theorem found44 : ∃ m, A225399 m = 44 := by
  apply certify 44 111320 3 [(31,1),(23,1),(19,1),(7,1),(5,1),(11,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime31,prime23,prime19,prime7,prime5,prime11,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b44_r (by decide +kernel)

private theorem b45_r0x0x : hits 242879 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,32,55,77,230,13,12,39,65,64,91,272,714,16,51,84,119,560,220,1104] := by decide +kernel
private theorem b45_r0x1x : hits 242879 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [23,22,69,68,160,1495,6279,390] := by decide +kernel
private theorem b45_r0x : hits 242879 1 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,32,55,77,230,13,12,39,65,64,91,272,714,16,51,84,119,560,220,1104,23,22,69,68,160,1495,6279,390] := pairHits 242879 1 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,32,55,77,230,13,12,39,65,64,91,272,714,16,51,84,119,560,220,1104] [23,22,69,68,160,1495,6279,390] b45_r0x0x b45_r0x1x
private theorem b45_r1x0x : hits 242879 157 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [156,2040,8007] := by decide +kernel
private theorem b45_r1x1x : hits 242879 3611 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [] := by decide +kernel
private theorem b45_r1x : hits 242879 157 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [156,2040,8007] := pairHits 242879 157 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [156,2040,8007] [] b45_r1x0x b45_r1x1x
private theorem b45_r : hits 242879 1 [(157,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,32,55,77,230,13,12,39,65,64,91,272,714,16,51,84,119,560,220,1104,23,22,69,68,160,1495,6279,390,156,2040,8007] := pairHits 242879 1 157 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,21,20,34,104,11,10,33,32,55,77,230,13,12,39,65,64,91,272,714,16,51,84,119,560,220,1104,23,22,69,68,160,1495,6279,390] [156,2040,8007] b45_r0x b45_r1x
private theorem found45 : ∃ m, A225399 m = 45 := by
  apply certify 45 242879 6 [(157,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime157,prime23,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b45_r (by decide +kernel)

private theorem b46_r0x0x : hits 1857028095 1 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,77,230,384,13,12,39,65,64,91,90,4095,143,1287,23,22,69,207,160,252,896,10464] := by decide +kernel
private theorem b46_r0x1x : hits 1857028095 109 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [109,545,2288,7084] := by decide +kernel
private theorem b46_r0x : hits 1857028095 1 [(109,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,77,230,384,13,12,39,65,64,91,90,4095,143,1287,23,22,69,207,160,252,896,10464,109,545,2288,7084] := pairHits 1857028095 1 109 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,77,230,384,13,12,39,65,64,91,90,4095,143,1287,23,22,69,207,160,252,896,10464] [109,545,2288,7084] b46_r0x0x b46_r0x1x
private theorem b46_r1x0x : hits 1857028095 29123 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b46_r1x1x : hits 1857028095 3174407 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b46_r1x : hits 1857028095 29123 [(109,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 1857028095 29123 109 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b46_r1x0x b46_r1x1x
private theorem b46_r : hits 1857028095 1 [(29123,1),(109,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,77,230,384,13,12,39,65,64,91,90,4095,143,1287,23,22,69,207,160,252,896,10464,109,545,2288,7084] := pairHits 1857028095 1 29123 [(109,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,77,230,384,13,12,39,65,64,91,90,4095,143,1287,23,22,69,207,160,252,896,10464,109,545,2288,7084] [] b46_r0x b46_r1x
private theorem found46 : ∃ m, A225399 m = 46 := by
  apply certify 46 1857028095 20 [(29123,1),(109,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime29123,prime109,prime23,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b46_r (by decide +kernel)

private theorem b47_r0x0x0x : hits 5393203199 1 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560] := by decide +kernel
private theorem b47_r0x0x1x : hits 5393203199 19 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [19,18,56,170,95,475,132,399,5984,209] := by decide +kernel
private theorem b47_r0x0x : hits 5393203199 1 [(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560,19,18,56,170,95,475,132,399,5984,209] := pairHits 5393203199 1 19 [(17,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560] [19,18,56,170,95,475,132,399,5984,209] b47_r0x0x0x b47_r0x0x1x
private theorem b47_r0x1x0x : hits 5393203199 10667 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b47_r0x1x1x : hits 5393203199 202673 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b47_r0x1x : hits 5393203199 10667 [(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 5393203199 10667 19 [(17,1),(11,1),(7,1),(5,2),(3,2)] [] [] b47_r0x1x0x b47_r0x1x1x
private theorem b47_r0x : hits 5393203199 1 [(10667,1),(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560,19,18,56,170,95,475,132,399,5984,209] := pairHits 5393203199 1 10667 [(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560,19,18,56,170,95,475,132,399,5984,209] [] b47_r0x0x b47_r0x1x
private theorem b47_r1x0x0x : hits 5393203199 29741 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b47_r1x0x1x : hits 5393203199 565079 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b47_r1x0x : hits 5393203199 29741 [(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 5393203199 29741 19 [(17,1),(11,1),(7,1),(5,2),(3,2)] [] [] b47_r1x0x0x b47_r1x0x1x
private theorem b47_r1x1x0x : hits 5393203199 317247247 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b47_r1x1x1x : hits 5393203199 6027697693 [(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b47_r1x1x : hits 5393203199 317247247 [(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 5393203199 317247247 19 [(17,1),(11,1),(7,1),(5,2),(3,2)] [] [] b47_r1x1x0x b47_r1x1x1x
private theorem b47_r1x : hits 5393203199 29741 [(10667,1),(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 5393203199 29741 10667 [(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] [] [] b47_r1x0x b47_r1x1x
private theorem b47_r : hits 5393203199 1 [(29741,1),(10667,1),(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560,19,18,56,170,95,475,132,399,5984,209] := pairHits 5393203199 1 29741 [(10667,1),(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,24,75,224,7,6,21,20,63,35,34,175,11,10,33,32,99,55,76,384,17,16,50,153,152,84,255,119,560,19,18,56,170,95,475,132,399,5984,209] [] b47_r0x b47_r1x
private theorem found47 : ∃ m, A225399 m = 47 := by
  apply certify 47 5393203199 14 [(29741,1),(10667,1),(19,1),(17,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime29741,prime10667,prime19,prime17,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b47_r (by decide +kernel)

private theorem b48_r0x0x : hits 133055 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,54,77,230,2079,13,12,39,351,65,64,91,90,4094,143,1287] := by decide +kernel
private theorem b48_r0x1x : hits 133055 23 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [23,22,69,207,160,252] := by decide +kernel
private theorem b48_r0x : hits 133055 1 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,54,77,230,2079,13,12,39,351,65,64,91,90,4094,143,1287,23,22,69,207,160,252] := pairHits 133055 1 23 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,54,77,230,2079,13,12,39,351,65,64,91,90,4094,143,1287] [23,22,69,207,160,252] b48_r0x0x b48_r0x1x
private theorem b48_r1x0x : hits 133055 89 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [89,88,4004,623] := by decide +kernel
private theorem b48_r1x1x : hits 133055 2047 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b48_r1x : hits 133055 89 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [89,88,4004,623] := pairHits 133055 89 23 [(13,1),(11,1),(7,1),(5,1),(3,3)] [89,88,4004,623] [] b48_r1x0x b48_r1x1x
private theorem b48_r : hits 133055 1 [(89,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,54,77,230,2079,13,12,39,351,65,64,91,90,4094,143,1287,23,22,69,207,160,252,89,88,4004,623] := pairHits 133055 1 89 [(23,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,7,6,21,20,63,35,104,11,10,32,55,54,77,230,2079,13,12,39,351,65,64,91,90,4094,143,1287,23,22,69,207,160,252] [89,88,4004,623] b48_r0x b48_r1x
private theorem found48 : ∃ m, A225399 m = 48 := by
  apply certify 48 133055 6 [(89,1),(23,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime89,prime23,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b48_r (by decide +kernel)

private theorem b49_r0x0x : hits 41040 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,164,494,77,76,13,12,39,38,65,90,819,455,143] := by decide +kernel
private theorem b49_r0x1x : hits 41040 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,285,132,209,208,246] := by decide +kernel
private theorem b49_r0x : hits 41040 1 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,164,494,77,76,13,12,39,38,65,90,819,455,143,19,18,56,285,132,209,208,246] := pairHits 41040 1 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,164,494,77,76,13,12,39,38,65,90,819,455,143] [19,18,56,285,132,209,208,246] b49_r0x0x b49_r0x1x
private theorem b49_r1x0x : hits 41040 41 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [41,40,615,286,532] := by decide +kernel
private theorem b49_r1x1x : hits 41040 779 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [779] := by decide +kernel
private theorem b49_r1x : hits 41040 41 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [41,40,615,286,532,779] := pairHits 41040 41 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [41,40,615,286,532] [779] b49_r1x0x b49_r1x1x
private theorem b49_r : hits 41040 1 [(41,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,164,494,77,76,13,12,39,38,65,90,819,455,143,19,18,56,285,132,209,208,246,41,40,615,286,532,779] := pairHits 41040 1 41 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,189,35,104,11,10,55,54,164,494,77,76,13,12,39,38,65,90,819,455,143,19,18,56,285,132,209,208,246] [41,40,615,286,532,779] b49_r0x b49_r1x
private theorem found49 : ∃ m, A225399 m = 49 := by
  apply certify 49 41040 4 [(41,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime41,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b49_r (by decide +kernel)

private theorem b50_r0x0x : hits 345344 1 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,104,11,10,32,55,77,76,230,384,13,12,39,38,65,64,91,455,142,19,56,95,285,284,132,209,208] := by decide +kernel
private theorem b50_r0x1x : hits 345344 23 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [23,22,69,114,160,759,896,2184,5680] := by decide +kernel
private theorem b50_r0x : hits 345344 1 [(23,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,104,11,10,32,55,77,76,230,384,13,12,39,38,65,64,91,455,142,19,56,95,285,284,132,209,208,23,22,69,114,160,759,896,2184,5680] := pairHits 345344 1 23 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,21,20,104,11,10,32,55,77,76,230,384,13,12,39,38,65,64,91,455,142,19,56,95,285,284,132,209,208] [23,22,69,114,160,759,896,2184,5680] b50_r0x0x b50_r0x1x
private theorem b50_r1x0x : hits 345344 71 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [70,1064,780,923,4047] := by decide +kernel
private theorem b50_r1x1x : hits 345344 1633 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [] := by decide +kernel
private theorem b50_r1x : hits 345344 71 [(23,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [70,1064,780,923,4047] := pairHits 345344 71 23 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [70,1064,780,923,4047] [] b50_r1x0x b50_r1x1x
private theorem b50_r : hits 345344 1 [(71,1),(23,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] = [3,2,5,4,15,14,7,6,21,20,104,11,10,32,55,77,76,230,384,13,12,39,38,65,64,91,455,142,19,56,95,285,284,132,209,208,23,22,69,114,160,759,896,2184,5680,70,1064,780,923,4047] := pairHits 345344 1 71 [(23,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)] [3,2,5,4,15,14,7,6,21,20,104,11,10,32,55,77,76,230,384,13,12,39,38,65,64,91,455,142,19,56,95,285,284,132,209,208,23,22,69,114,160,759,896,2184,5680] [70,1064,780,923,4047] b50_r0x b50_r1x
private theorem found50 : ∃ m, A225399 m = 50 := by
  apply certify 50 345344 8 [(71,1),(23,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,1)]
  · simp only [List.all_cons,List.all_nil,prime71,prime23,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b50_r (by decide +kernel)

private theorem b51_r0x0x0x : hits 1081080 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714] := by decide +kernel
private theorem b51_r0x0x1x : hits 1081080 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [17,51,153,152,84,119,594,935,220] := by decide +kernel
private theorem b51_r0x0x : hits 1081080 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714,17,51,153,152,84,119,594,935,220] := pairHits 1081080 1 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714] [17,51,153,152,84,119,594,935,220] b51_r0x0x0x b51_r0x0x1x
private theorem b51_r0x1x0x : hits 1081080 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,285,132,209] := by decide +kernel
private theorem b51_r0x1x1x : hits 1081080 323 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b51_r0x1x : hits 1081080 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,285,132,209] := pairHits 1081080 19 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [19,18,56,170,285,132,209] [] b51_r0x1x0x b51_r0x1x1x
private theorem b51_r0x : hits 1081080 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714,17,51,153,152,84,119,594,935,220,19,18,56,170,285,132,209] := pairHits 1081080 1 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714,17,51,153,152,84,119,594,935,220] [19,18,56,170,285,132,209] b51_r0x0x b51_r0x1x
private theorem b51_r1x0x0x : hits 1081080 3347 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b51_r1x0x1x : hits 1081080 56899 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b51_r1x0x : hits 1081080 3347 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 1081080 3347 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b51_r1x0x0x b51_r1x0x1x
private theorem b51_r1x1x0x : hits 1081080 63593 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b51_r1x1x1x : hits 1081080 1081081 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b51_r1x1x : hits 1081080 63593 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 1081080 63593 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b51_r1x1x0x b51_r1x1x1x
private theorem b51_r1x : hits 1081080 3347 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 1081080 3347 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b51_r1x0x b51_r1x1x
private theorem b51_r : hits 1081080 1 [(3347,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714,17,51,153,152,84,119,594,935,220,19,18,56,170,285,132,209] := pairHits 1081080 1 3347 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,494,77,76,13,12,39,38,65,90,455,714,17,51,153,152,84,119,594,935,220,19,18,56,170,285,132,209] [] b51_r0x b51_r1x
private theorem found51 : ∃ m, A225399 m = 51 := by
  apply certify 51 1081080 3 [(3347,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime3347,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b51_r (by decide +kernel)

private theorem b52_r0x0x0x : hits 2468315135 1 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560] := by decide +kernel
private theorem b52_r0x0x1x : hits 2468315135 29 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [29,28,87,203,2639,1014,319,2464] := by decide +kernel
private theorem b52_r0x0x : hits 2468315135 1 [(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560,29,28,87,203,2639,1014,319,2464] := pairHits 2468315135 1 29 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560] [29,28,87,203,2639,1014,319,2464] b52_r0x0x0x b52_r0x0x1x
private theorem b52_r0x1x0x : hits 2468315135 211 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [210,1055,2320,34815] := by decide +kernel
private theorem b52_r0x1x1x : hits 2468315135 6119 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := by decide +kernel
private theorem b52_r0x1x : hits 2468315135 211 [(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [210,1055,2320,34815] := pairHits 2468315135 211 29 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [210,1055,2320,34815] [] b52_r0x1x0x b52_r0x1x1x
private theorem b52_r0x : hits 2468315135 1 [(211,1),(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560,29,28,87,203,2639,1014,319,2464,210,1055,2320,34815] := pairHits 2468315135 1 211 [(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560,29,28,87,203,2639,1014,319,2464] [210,1055,2320,34815] b52_r0x0x b52_r0x1x
private theorem b52_r1x0x0x : hits 2468315135 9157 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := by decide +kernel
private theorem b52_r1x0x1x : hits 2468315135 265553 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := by decide +kernel
private theorem b52_r1x0x : hits 2468315135 9157 [(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := pairHits 2468315135 9157 29 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [] [] b52_r1x0x0x b52_r1x0x1x
private theorem b52_r1x1x0x : hits 2468315135 1932127 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := by decide +kernel
private theorem b52_r1x1x1x : hits 2468315135 56031683 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := by decide +kernel
private theorem b52_r1x1x : hits 2468315135 1932127 [(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := pairHits 2468315135 1932127 29 [(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [] [] b52_r1x1x0x b52_r1x1x1x
private theorem b52_r1x : hits 2468315135 9157 [(211,1),(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [] := pairHits 2468315135 9157 211 [(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [] [] b52_r1x0x b52_r1x1x
private theorem b52_r : hits 2468315135 1 [(9157,1),(211,1),(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] = [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560,29,28,87,203,2639,1014,319,2464,210,1055,2320,34815] := pairHits 2468315135 1 9157 [(211,1),(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)] [13,12,169,168,3,2,39,5,4,65,64,844,15,14,7,6,21,20,272,34,5915,104,11,10,33,32,55,714,77,231,384,16,220,51,84,255,119,4641,4640,560,29,28,87,203,2639,1014,319,2464,210,1055,2320,34815] [] b52_r0x b52_r1x
private theorem found52 : ∃ m, A225399 m = 52 := by
  apply certify 52 2468315135 15 [(9157,1),(211,1),(29,1),(17,1),(11,1),(7,1),(5,1),(3,1),(13,2)]
  · simp only [List.all_cons,List.all_nil,prime9157,prime211,prime29,prime17,prime11,prime7,prime5,prime3,prime13,Bool.and_true]
  · decide +kernel
  · exact checkedCard b52_r (by decide +kernel)

private theorem b53_r0x0x0x : hits 966735 1 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252] := by decide +kernel
private theorem b53_r0x0x1x : hits 966735 31 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [30,92,279,154,216,3255,1704,3564] := by decide +kernel
private theorem b53_r0x0x : hits 966735 1 [(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252,30,92,279,154,216,3255,1704,3564] := pairHits 966735 1 31 [(23,1),(11,1),(7,1),(5,1),(3,4)] [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252] [30,92,279,154,216,3255,1704,3564] b53_r0x0x0x b53_r0x0x1x
private theorem b53_r0x1x0x : hits 966735 37 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [36,111,110,185,184,1295,851] := by decide +kernel
private theorem b53_r0x1x1x : hits 966735 1147 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [] := by decide +kernel
private theorem b53_r0x1x : hits 966735 37 [(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [36,111,110,185,184,1295,851] := pairHits 966735 37 31 [(23,1),(11,1),(7,1),(5,1),(3,4)] [36,111,110,185,184,1295,851] [] b53_r0x1x0x b53_r0x1x1x
private theorem b53_r0x : hits 966735 1 [(37,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252,30,92,279,154,216,3255,1704,3564,36,111,110,185,184,1295,851] := pairHits 966735 1 37 [(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252,30,92,279,154,216,3255,1704,3564] [36,111,110,185,184,1295,851] b53_r0x0x b53_r0x1x
private theorem b53_r1x0x0x : hits 966735 71 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [71,70,496,2484,3905] := by decide +kernel
private theorem b53_r1x0x1x : hits 966735 2201 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [] := by decide +kernel
private theorem b53_r1x0x : hits 966735 71 [(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [71,70,496,2484,3905] := pairHits 966735 71 31 [(23,1),(11,1),(7,1),(5,1),(3,4)] [71,70,496,2484,3905] [] b53_r1x0x0x b53_r1x0x1x
private theorem b53_r1x1x0x : hits 966735 2627 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [] := by decide +kernel
private theorem b53_r1x1x1x : hits 966735 81437 [(23,1),(11,1),(7,1),(5,1),(3,4)] = [] := by decide +kernel
private theorem b53_r1x1x : hits 966735 2627 [(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [] := pairHits 966735 2627 31 [(23,1),(11,1),(7,1),(5,1),(3,4)] [] [] b53_r1x1x0x b53_r1x1x1x
private theorem b53_r1x : hits 966735 71 [(37,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [71,70,496,2484,3905] := pairHits 966735 71 37 [(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] [71,70,496,2484,3905] [] b53_r1x0x b53_r1x1x
private theorem b53_r : hits 966735 1 [(71,1),(37,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] = [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252,30,92,279,154,216,3255,1704,3564,36,111,110,185,184,1295,851,71,70,496,2484,3905] := pairHits 966735 1 71 [(37,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)] [3,2,9,8,27,80,5,4,15,14,45,44,7,6,21,20,62,567,35,11,10,296,55,54,495,230,23,22,69,620,1035,161,252,30,92,279,154,216,3255,1704,3564,36,111,110,185,184,1295,851] [71,70,496,2484,3905] b53_r0x b53_r1x
private theorem found53 : ∃ m, A225399 m = 53 := by
  apply certify 53 966735 4 [(71,1),(37,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime71,prime37,prime31,prime23,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b53_r (by decide +kernel)

private theorem b54_r0x0x : hits 1123199 1 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,224,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,77,231,2079,384,13,12,39,116,351,350,65,64,90,143] := by decide +kernel
private theorem b54_r0x1x : hits 1123199 29 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [29,28,87,260,144,319,377,2639] := by decide +kernel
private theorem b54_r0x : hits 1123199 1 [(29,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,224,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,77,231,2079,384,13,12,39,116,351,350,65,64,90,143,29,28,87,260,144,319,377,2639] := pairHits 1123199 1 29 [(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,25,24,224,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,77,231,2079,384,13,12,39,116,351,350,65,64,90,143] [29,28,87,260,144,319,377,2639] b54_r0x0x b54_r0x1x
private theorem b54_r1x0x : hits 1123199 503 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [503,1508,3520] := by decide +kernel
private theorem b54_r1x1x : hits 1123199 14587 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b54_r1x : hits 1123199 503 [(29,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [503,1508,3520] := pairHits 1123199 503 29 [(13,1),(11,1),(7,1),(5,2),(3,3)] [503,1508,3520] [] b54_r1x0x b54_r1x1x
private theorem b54_r : hits 1123199 1 [(503,1),(29,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,224,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,77,231,2079,384,13,12,39,116,351,350,65,64,90,143,29,28,87,260,144,319,377,2639,503,1508,3520] := pairHits 1123199 1 503 [(29,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,25,24,224,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,77,231,2079,384,13,12,39,116,351,350,65,64,90,143,29,28,87,260,144,319,377,2639] [503,1508,3520] b54_r0x b54_r1x
private theorem found54 : ∃ m, A225399 m = 54 := by
  apply certify 54 1123199 7 [(503,1),(29,1),(13,1),(11,1),(7,1),(5,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime503,prime29,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b54_r (by decide +kernel)

private theorem b55_r0x0x : hits 22404095 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,35,34,104,11,10,33,32,55,77,231,384,13,12,39,116,65,64,90,272,143,714,17,16,51,153,84,255,119,560,935,220,4640] := by decide +kernel
private theorem b55_r0x1x : hits 22404095 29 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [29,28,87,260,144,203,319,2639,2464] := by decide +kernel
private theorem b55_r0x : hits 22404095 1 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,35,34,104,11,10,33,32,55,77,231,384,13,12,39,116,65,64,90,272,143,714,17,16,51,153,84,255,119,560,935,220,4640,29,28,87,260,144,203,319,2639,2464] := pairHits 22404095 1 29 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,63,35,34,104,11,10,33,32,55,77,231,384,13,12,39,116,65,64,90,272,143,714,17,16,51,153,84,255,119,560,935,220,4640] [29,28,87,260,144,203,319,2639,2464] b55_r0x0x b55_r0x1x
private theorem b55_r1x0x : hits 22404095 22073 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b55_r1x1x : hits 22404095 640117 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b55_r1x : hits 22404095 22073 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 22404095 22073 29 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b55_r1x0x b55_r1x1x
private theorem b55_r : hits 22404095 1 [(22073,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,35,34,104,11,10,33,32,55,77,231,384,13,12,39,116,65,64,90,272,143,714,17,16,51,153,84,255,119,560,935,220,4640,29,28,87,260,144,203,319,2639,2464] := pairHits 22404095 1 22073 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,63,35,34,104,11,10,33,32,55,77,231,384,13,12,39,116,65,64,90,272,143,714,17,16,51,153,84,255,119,560,935,220,4640,29,28,87,260,144,203,319,2639,2464] [] b55_r0x b55_r1x
private theorem found55 : ∃ m, A225399 m = 55 := by
  apply certify 55 22404095 10 [(22073,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime22073,prime29,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b55_r (by decide +kernel)

private theorem b56_r0x0x0x : hits 1466640 1 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594] := by decide +kernel
private theorem b56_r0x0x1x : hits 1466640 23 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [23,22,69,68,620,252,483] := by decide +kernel
private theorem b56_r0x0x : hits 1466640 1 [(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594,23,22,69,68,620,252,483] := pairHits 1466640 1 23 [(17,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594] [23,22,69,68,620,252,483] b56_r0x0x0x b56_r0x0x1x
private theorem b56_r0x1x0x : hits 1466640 31 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [30,92,279,340,154,216,527,5796] := by decide +kernel
private theorem b56_r0x1x1x : hits 1466640 713 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [713] := by decide +kernel
private theorem b56_r0x1x : hits 1466640 31 [(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [30,92,279,340,154,216,527,5796,713] := pairHits 1466640 31 23 [(17,1),(7,1),(5,1),(11,2),(3,3)] [30,92,279,340,154,216,527,5796] [713] b56_r0x1x0x b56_r0x1x1x
private theorem b56_r0x : hits 1466640 1 [(31,1),(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594,23,22,69,68,620,252,483,30,92,279,340,154,216,527,5796,713] := pairHits 1466640 1 31 [(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594,23,22,69,68,620,252,483] [30,92,279,340,154,216,527,5796,713] b56_r0x0x b56_r0x1x
private theorem b56_r1x0x0x : hits 1466640 97 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [2618,484,679] := by decide +kernel
private theorem b56_r1x0x1x : hits 1466640 2231 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [2231] := by decide +kernel
private theorem b56_r1x0x : hits 1466640 97 [(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [2618,484,679,2231] := pairHits 1466640 97 23 [(17,1),(7,1),(5,1),(11,2),(3,3)] [2618,484,679] [2231] b56_r1x0x0x b56_r1x0x1x
private theorem b56_r1x1x0x : hits 1466640 3007 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [] := by decide +kernel
private theorem b56_r1x1x1x : hits 1466640 69161 [(17,1),(7,1),(5,1),(11,2),(3,3)] = [] := by decide +kernel
private theorem b56_r1x1x : hits 1466640 3007 [(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [] := pairHits 1466640 3007 23 [(17,1),(7,1),(5,1),(11,2),(3,3)] [] [] b56_r1x1x0x b56_r1x1x1x
private theorem b56_r1x : hits 1466640 97 [(31,1),(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [2618,484,679,2231] := pairHits 1466640 97 31 [(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] [2618,484,679,2231] [] b56_r1x0x b56_r1x1x
private theorem b56_r : hits 1466640 1 [(97,1),(31,1),(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594,23,22,69,68,620,252,483,30,92,279,340,154,216,527,5796,713,2618,484,679,2231] := pairHits 1466640 1 97 [(31,1),(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,11,10,33,120,5,4,15,14,45,44,135,55,54,495,7,6,21,20,62,230,35,34,17,16,153,459,186,560,84,119,594,23,22,69,68,620,252,483,30,92,279,340,154,216,527,5796,713] [2618,484,679,2231] b56_r0x b56_r1x
private theorem found56 : ∃ m, A225399 m = 56 := by
  apply certify 56 1466640 4 [(97,1),(31,1),(23,1),(17,1),(7,1),(5,1),(11,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime97,prime31,prime23,prime17,prime7,prime5,prime11,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b56_r (by decide +kernel)

private theorem b57_r0x0x0x0x : hits 3046680 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142] := by decide +kernel
private theorem b57_r0x0x0x1x : hits 3046680 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [30,93,279,155,154,216,1704,2820] := by decide +kernel
private theorem b57_r0x0x0x : hits 3046680 1 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820] := pairHits 3046680 1 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142] [30,93,279,155,154,216,1704,2820] b57_r0x0x0x0x b57_r0x0x0x1x
private theorem b57_r0x0x1x0x : hits 3046680 47 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [141,140,234,329] := by decide +kernel
private theorem b57_r0x0x1x1x : hits 3046680 1457 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r0x0x1x : hits 3046680 47 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [141,140,234,329] := pairHits 3046680 47 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [141,140,234,329] [] b57_r0x0x1x0x b57_r0x0x1x1x
private theorem b57_r0x0x : hits 3046680 1 [(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820,141,140,234,329] := pairHits 3046680 1 47 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820] [141,140,234,329] b57_r0x0x0x b57_r0x0x1x
private theorem b57_r0x1x0x0x : hits 3046680 71 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [71,70,497,780,3905,923,10152] := by decide +kernel
private theorem b57_r0x1x0x1x : hits 3046680 2201 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r0x1x0x : hits 3046680 71 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [71,70,497,780,3905,923,10152] := pairHits 3046680 71 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [71,70,497,780,3905,923,10152] [] b57_r0x1x0x0x b57_r0x1x0x1x
private theorem b57_r0x1x1x0x : hits 3046680 3337 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [10010] := by decide +kernel
private theorem b57_r0x1x1x1x : hits 3046680 103447 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r0x1x1x : hits 3046680 3337 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [10010] := pairHits 3046680 3337 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [10010] [] b57_r0x1x1x0x b57_r0x1x1x1x
private theorem b57_r0x1x : hits 3046680 71 [(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [71,70,497,780,3905,923,10152,10010] := pairHits 3046680 71 47 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [71,70,497,780,3905,923,10152] [10010] b57_r0x1x0x b57_r0x1x1x
private theorem b57_r0x : hits 3046680 1 [(71,1),(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820,141,140,234,329,71,70,497,780,3905,923,10152,10010] := pairHits 3046680 1 71 [(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820,141,140,234,329] [71,70,497,780,3905,923,10152,10010] b57_r0x0x b57_r0x1x
private theorem b57_r1x0x0x0x : hits 3046680 83 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [83,248,123255,6390,1079] := by decide +kernel
private theorem b57_r1x0x0x1x : hits 3046680 2573 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [2573] := by decide +kernel
private theorem b57_r1x0x0x : hits 3046680 83 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [83,248,123255,6390,1079,2573] := pairHits 3046680 83 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [83,248,123255,6390,1079] [2573] b57_r1x0x0x0x b57_r1x0x0x1x
private theorem b57_r1x0x1x0x : hits 3046680 3901 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r1x0x1x1x : hits 3046680 120931 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r1x0x1x : hits 3046680 3901 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 3046680 3901 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b57_r1x0x1x0x b57_r1x0x1x1x
private theorem b57_r1x0x : hits 3046680 83 [(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [83,248,123255,6390,1079,2573] := pairHits 3046680 83 47 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [83,248,123255,6390,1079,2573] [] b57_r1x0x0x b57_r1x0x1x
private theorem b57_r1x1x0x0x : hits 3046680 5893 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r1x1x0x1x : hits 3046680 182683 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r1x1x0x : hits 3046680 5893 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 3046680 5893 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b57_r1x1x0x0x b57_r1x1x0x1x
private theorem b57_r1x1x1x0x : hits 3046680 276971 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r1x1x1x1x : hits 3046680 8586101 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b57_r1x1x1x : hits 3046680 276971 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 3046680 276971 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b57_r1x1x1x0x b57_r1x1x1x1x
private theorem b57_r1x1x : hits 3046680 5893 [(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 3046680 5893 47 [(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b57_r1x1x0x b57_r1x1x1x
private theorem b57_r1x : hits 3046680 83 [(71,1),(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [83,248,123255,6390,1079,2573] := pairHits 3046680 83 71 [(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [83,248,123255,6390,1079,2573] [] b57_r1x0x b57_r1x1x
private theorem b57_r : hits 3046680 1 [(83,1),(71,1),(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820,141,140,234,329,71,70,497,780,3905,923,10152,10010,83,248,123255,6390,1079,2573] := pairHits 3046680 1 83 [(71,1),(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,7,6,21,20,62,188,35,104,11,10,55,54,165,77,13,12,39,65,90,1364,142,30,93,279,155,154,216,1704,2820,141,140,234,329,71,70,497,780,3905,923,10152,10010] [83,248,123255,6390,1079,2573] b57_r0x b57_r1x
private theorem found57 : ∃ m, A225399 m = 57 := by
  apply certify 57 3046680 3 [(83,1),(71,1),(47,1),(31,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime83,prime71,prime47,prime31,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b57_r (by decide +kernel)

private theorem b58_r0x0x0x : hits 412775 1 [(11,1),(7,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539] := by decide +kernel
private theorem b58_r0x0x1x : hits 412775 13 [(11,1),(7,2),(5,2),(3,4)] = [13,12,39,38,350,65,195,324,2925,90,455,3002] := by decide +kernel
private theorem b58_r0x0x : hits 412775 1 [(13,1),(11,1),(7,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539,13,12,39,38,350,65,195,324,2925,90,455,3002] := pairHits 412775 1 13 [(11,1),(7,2),(5,2),(3,4)] [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539] [13,12,39,38,350,65,195,324,2925,90,455,3002] b58_r0x0x0x b58_r0x0x1x
private theorem b58_r0x1x0x : hits 412775 19 [(11,1),(7,2),(5,2),(3,4)] = [19,18,56,1539,285,474,132,209] := by decide +kernel
private theorem b58_r0x1x1x : hits 412775 247 [(11,1),(7,2),(5,2),(3,4)] = [] := by decide +kernel
private theorem b58_r0x1x : hits 412775 19 [(13,1),(11,1),(7,2),(5,2),(3,4)] = [19,18,56,1539,285,474,132,209] := pairHits 412775 19 13 [(11,1),(7,2),(5,2),(3,4)] [19,18,56,1539,285,474,132,209] [] b58_r0x1x0x b58_r0x1x1x
private theorem b58_r0x : hits 412775 1 [(19,1),(13,1),(11,1),(7,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539,13,12,39,38,350,65,195,324,2925,90,455,3002,19,18,56,1539,285,474,132,209] := pairHits 412775 1 19 [(13,1),(11,1),(7,2),(5,2),(3,4)] [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539,13,12,39,38,350,65,195,324,2925,90,455,3002] [19,18,56,1539,285,474,132,209] b58_r0x0x b58_r0x1x
private theorem b58_r1x0x0x : hits 412775 79 [(11,1),(7,2),(5,2),(3,4)] = [78,395,1975] := by decide +kernel
private theorem b58_r1x0x1x : hits 412775 1027 [(11,1),(7,2),(5,2),(3,4)] = [1026,3080] := by decide +kernel
private theorem b58_r1x0x : hits 412775 79 [(13,1),(11,1),(7,2),(5,2),(3,4)] = [78,395,1975,1026,3080] := pairHits 412775 79 13 [(11,1),(7,2),(5,2),(3,4)] [78,395,1975] [1026,3080] b58_r1x0x0x b58_r1x0x1x
private theorem b58_r1x1x0x : hits 412775 1501 [(11,1),(7,2),(5,2),(3,4)] = [] := by decide +kernel
private theorem b58_r1x1x1x : hits 412775 19513 [(11,1),(7,2),(5,2),(3,4)] = [] := by decide +kernel
private theorem b58_r1x1x : hits 412775 1501 [(13,1),(11,1),(7,2),(5,2),(3,4)] = [] := pairHits 412775 1501 13 [(11,1),(7,2),(5,2),(3,4)] [] [] b58_r1x1x0x b58_r1x1x1x
private theorem b58_r1x : hits 412775 79 [(19,1),(13,1),(11,1),(7,2),(5,2),(3,4)] = [78,395,1975,1026,3080] := pairHits 412775 79 19 [(13,1),(11,1),(7,2),(5,2),(3,4)] [78,395,1975,1026,3080] [] b58_r1x0x b58_r1x1x
private theorem b58_r : hits 412775 1 [(79,1),(19,1),(13,1),(11,1),(7,2),(5,2),(3,4)] = [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539,13,12,39,38,350,65,195,324,2925,90,455,3002,19,18,56,1539,285,474,132,209,78,395,1975,1026,3080] := pairHits 412775 1 79 [(19,1),(13,1),(11,1),(7,2),(5,2),(3,4)] [3,2,9,8,27,26,5,4,14,44,25,24,75,7,6,21,20,189,35,104,315,49,440,11,10,99,98,55,54,494,77,76,539,13,12,39,38,350,65,195,324,2925,90,455,3002,19,18,56,1539,285,474,132,209] [78,395,1975,1026,3080] b58_r0x b58_r1x
private theorem found58 : ∃ m, A225399 m = 58 := by
  apply certify 58 412775 3 [(79,1),(19,1),(13,1),(11,1),(7,2),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime79,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b58_r (by decide +kernel)

private theorem b59_r0x0x0x : hits 3312189440 1 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384] := by decide +kernel
private theorem b59_r0x0x1x : hits 3312189440 17 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [17,16,153,152,84,255,119,594,560] := by decide +kernel
private theorem b59_r0x0x : hits 3312189440 1 [(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384,17,16,153,152,84,255,119,594,560] := pairHits 3312189440 1 17 [(11,1),(7,1),(5,1),(19,2),(3,3)] [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384] [17,16,153,152,84,255,119,594,560] b59_r0x0x0x b59_r0x0x1x
private theorem b59_r0x1x0x : hits 3312189440 29 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [29,28,87,144,203,608,319,1595] := by decide +kernel
private theorem b59_r0x1x1x : hits 3312189440 493 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [2464] := by decide +kernel
private theorem b59_r0x1x : hits 3312189440 29 [(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [29,28,87,144,203,608,319,1595,2464] := pairHits 3312189440 29 17 [(11,1),(7,1),(5,1),(19,2),(3,3)] [29,28,87,144,203,608,319,1595] [2464] b59_r0x1x0x b59_r0x1x1x
private theorem b59_r0x : hits 3312189440 1 [(29,1),(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384,17,16,153,152,84,255,119,594,560,29,28,87,144,203,608,319,1595,2464] := pairHits 3312189440 1 29 [(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384,17,16,153,152,84,255,119,594,560] [29,28,87,144,203,608,319,1595,2464] b59_r0x0x b59_r0x1x
private theorem b59_r1x0x0x : hits 3312189440 22621 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := by decide +kernel
private theorem b59_r1x0x1x : hits 3312189440 384557 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := by decide +kernel
private theorem b59_r1x0x : hits 3312189440 22621 [(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := pairHits 3312189440 22621 17 [(11,1),(7,1),(5,1),(19,2),(3,3)] [] [] b59_r1x0x0x b59_r1x0x1x
private theorem b59_r1x1x0x : hits 3312189440 656009 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := by decide +kernel
private theorem b59_r1x1x1x : hits 3312189440 11152153 [(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := by decide +kernel
private theorem b59_r1x1x : hits 3312189440 656009 [(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := pairHits 3312189440 656009 17 [(11,1),(7,1),(5,1),(19,2),(3,3)] [] [] b59_r1x1x0x b59_r1x1x1x
private theorem b59_r1x : hits 3312189440 22621 [(29,1),(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [] := pairHits 3312189440 22621 29 [(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] [] [] b59_r1x0x b59_r1x1x
private theorem b59_r : hits 3312189440 1 [(22621,1),(29,1),(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] = [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384,17,16,153,152,84,255,119,594,560,29,28,87,144,203,608,319,1595,2464] := pairHits 3312189440 1 22621 [(29,1),(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)] [3,2,9,8,27,19,18,57,56,170,512,360,3248,5,4,15,14,44,135,95,7,6,21,20,63,189,132,35,34,5984,11,10,33,32,209,55,54,1044,76,231,384,17,16,153,152,84,255,119,594,560,29,28,87,144,203,608,319,1595,2464] [] b59_r0x b59_r1x
private theorem found59 : ∃ m, A225399 m = 59 := by
  apply certify 59 3312189440 18 [(22621,1),(29,1),(17,1),(11,1),(7,1),(5,1),(19,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime22621,prime29,prime17,prime11,prime7,prime5,prime19,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b59_r (by decide +kernel)

private theorem b60_r0x0x0x : hits 1915199 1 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143] := by decide +kernel
private theorem b60_r0x0x1x : hits 1915199 19 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [19,18,56,95,285,132,399,209,208] := by decide +kernel
private theorem b60_r0x0x : hits 1915199 1 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143,19,18,56,95,285,132,399,209,208] := pairHits 1915199 1 19 [(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143] [19,18,56,95,285,132,399,209,208] b60_r0x0x0x b60_r0x0x1x
private theorem b60_r0x1x0x : hits 1915199 59 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [59,176,531,649] := by decide +kernel
private theorem b60_r0x1x1x : hits 1915199 1121 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [1120] := by decide +kernel
private theorem b60_r0x1x : hits 1915199 59 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [59,176,531,649,1120] := pairHits 1915199 59 19 [(13,1),(11,1),(7,1),(5,2),(3,2)] [59,176,531,649] [1120] b60_r0x1x0x b60_r0x1x1x
private theorem b60_r0x : hits 1915199 1 [(59,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143,19,18,56,95,285,132,399,209,208,59,176,531,649,1120] := pairHits 1915199 1 59 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143,19,18,56,95,285,132,399,209,208] [59,176,531,649,1120] b60_r0x0x b60_r0x1x
private theorem b60_r1x0x0x : hits 1915199 227 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [227,14300,2496,2950] := by decide +kernel
private theorem b60_r1x0x1x : hits 1915199 4313 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b60_r1x0x : hits 1915199 227 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [227,14300,2496,2950] := pairHits 1915199 227 19 [(13,1),(11,1),(7,1),(5,2),(3,2)] [227,14300,2496,2950] [] b60_r1x0x0x b60_r1x0x1x
private theorem b60_r1x1x0x : hits 1915199 13393 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b60_r1x1x1x : hits 1915199 254467 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b60_r1x1x : hits 1915199 13393 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 1915199 13393 19 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b60_r1x1x0x b60_r1x1x1x
private theorem b60_r1x : hits 1915199 227 [(59,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [227,14300,2496,2950] := pairHits 1915199 227 59 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [227,14300,2496,2950] [] b60_r1x0x b60_r1x1x
private theorem b60_r : hits 1915199 1 [(227,1),(59,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143,19,18,56,95,285,132,399,209,208,59,176,531,649,1120,227,14300,2496,2950] := pairHits 1915199 1 227 [(59,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,63,35,104,175,11,10,32,99,55,494,825,77,76,13,12,39,38,117,65,64,2925,90,455,454,143,19,18,56,95,285,132,399,209,208,59,176,531,649,1120] [227,14300,2496,2950] b60_r0x b60_r1x
private theorem found60 : ∃ m, A225399 m = 60 := by
  apply certify 60 1915199 6 [(227,1),(59,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime227,prime59,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b60_r (by decide +kernel)

private theorem b61_r0x0x0x : hits 4376735 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220] := by decide +kernel
private theorem b61_r0x0x1x : hits 4376735 31 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [31,30,279,155,154,340,1208,2015,527] := by decide +kernel
private theorem b61_r0x0x : hits 4376735 1 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220,31,30,279,155,154,340,1208,2015,527] := pairHits 4376735 1 31 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220] [31,30,279,155,154,340,1208,2015,527] b61_r0x0x0x b61_r0x0x1x
private theorem b61_r0x1x0x : hits 4376735 151 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [1359,1056] := by decide +kernel
private theorem b61_r0x1x1x : hits 4376735 4681 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [4680] := by decide +kernel
private theorem b61_r0x1x : hits 4376735 151 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [1359,1056,4680] := pairHits 4376735 151 31 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [1359,1056] [4680] b61_r0x1x0x b61_r0x1x1x
private theorem b61_r0x : hits 4376735 1 [(151,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220,31,30,279,155,154,340,1208,2015,527,1359,1056,4680] := pairHits 4376735 1 151 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220,31,30,279,155,154,340,1208,2015,527] [1359,1056,4680] b61_r0x0x b61_r0x1x
private theorem b61_r1x0x0x : hits 4376735 167 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [167,1169,2170] := by decide +kernel
private theorem b61_r1x0x1x : hits 4376735 5177 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [36239] := by decide +kernel
private theorem b61_r1x0x : hits 4376735 167 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [167,1169,2170,36239] := pairHits 4376735 167 31 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [167,1169,2170] [36239] b61_r1x0x0x b61_r1x0x1x
private theorem b61_r1x1x0x : hits 4376735 25217 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b61_r1x1x1x : hits 4376735 781727 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b61_r1x1x : hits 4376735 25217 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 4376735 25217 31 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b61_r1x1x0x b61_r1x1x1x
private theorem b61_r1x : hits 4376735 167 [(151,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [167,1169,2170,36239] := pairHits 4376735 167 151 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [167,1169,2170,36239] [] b61_r1x0x b61_r1x1x
private theorem b61_r : hits 4376735 1 [(167,1),(151,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220,31,30,279,155,154,340,1208,2015,527,1359,1056,4680,167,1169,2170,36239] := pairHits 4376735 1 167 [(151,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,62,35,34,104,11,10,33,32,55,495,77,13,12,39,65,90,272,1364,143,714,1001,17,16,51,153,84,119,186,560,935,3926,220,31,30,279,155,154,340,1208,2015,527,1359,1056,4680] [167,1169,2170,36239] b61_r0x b61_r1x
private theorem found61 : ∃ m, A225399 m = 61 := by
  apply certify 61 4376735 5 [(167,1),(151,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime167,prime151,prime31,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b61_r (by decide +kernel)

private theorem b62_r0x0x : hits 58572800 1 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,25,24,75,224,7,6,21,20,63,189,35,104,175,11,10,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,455,4095,143] := by decide +kernel
private theorem b62_r0x1x : hits 58572800 19 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [19,18,56,512,1539,95,285,132,399,209,208,1728] := by decide +kernel
private theorem b62_r0x : hits 58572800 1 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,25,24,75,224,7,6,21,20,63,189,35,104,175,11,10,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,455,4095,143,19,18,56,512,1539,95,285,132,399,209,208,1728] := pairHits 58572800 1 19 [(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,25,24,75,224,7,6,21,20,63,189,35,104,175,11,10,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,455,4095,143] [19,18,56,512,1539,95,285,132,399,209,208,1728] b62_r0x0x b62_r0x1x
private theorem b62_r1x0x : hits 58572800 5437 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b62_r1x1x : hits 58572800 103303 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b62_r1x : hits 58572800 5437 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 58572800 5437 19 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b62_r1x0x b62_r1x1x
private theorem b62_r : hits 58572800 1 [(5437,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,25,24,75,224,7,6,21,20,63,189,35,104,175,11,10,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,455,4095,143,19,18,56,512,1539,95,285,132,399,209,208,1728] := pairHits 58572800 1 5437 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,25,24,75,224,7,6,21,20,63,189,35,104,175,11,10,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,455,4095,143,19,18,56,512,1539,95,285,132,399,209,208,1728] [] b62_r0x b62_r1x
private theorem found62 : ∃ m, A225399 m = 62 := by
  apply certify 62 58572800 14 [(5437,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime5437,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b62_r (by decide +kernel)

private theorem b63_r0x0x0x : hits 2603600 1 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155] := by decide +kernel
private theorem b63_r0x0x1x : hits 2603600 13 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [13,12,39,65,220,1104,91,90,272,143,1287,714] := by decide +kernel
private theorem b63_r0x0x : hits 2603600 1 [(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155,13,12,39,65,220,1104,91,90,272,143,1287,714] := pairHits 2603600 1 13 [(11,1),(7,1),(17,2),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155] [13,12,39,65,220,1104,91,90,272,143,1287,714] b63_r0x0x0x b63_r0x0x1x
private theorem b63_r0x1x0x : hits 2603600 23 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [23,22,69,68,207,390,252] := by decide +kernel
private theorem b63_r0x1x1x : hits 2603600 299 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [299,1495] := by decide +kernel
private theorem b63_r0x1x : hits 2603600 23 [(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [23,22,69,68,207,390,252,299,1495] := pairHits 2603600 23 13 [(11,1),(7,1),(17,2),(5,2),(3,2)] [23,22,69,68,207,390,252] [299,1495] b63_r0x1x0x b63_r0x1x1x
private theorem b63_r0x : hits 2603600 1 [(23,1),(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155,13,12,39,65,220,1104,91,90,272,143,1287,714,23,22,69,68,207,390,252,299,1495] := pairHits 2603600 1 23 [(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155,13,12,39,65,220,1104,91,90,272,143,1287,714] [23,22,69,68,207,390,252,299,1495] b63_r0x0x b63_r0x1x
private theorem b63_r1x0x0x : hits 2603600 283 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [849,1980] := by decide +kernel
private theorem b63_r1x0x1x : hits 2603600 3679 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [] := by decide +kernel
private theorem b63_r1x0x : hits 2603600 283 [(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [849,1980] := pairHits 2603600 283 13 [(11,1),(7,1),(17,2),(5,2),(3,2)] [849,1980] [] b63_r1x0x0x b63_r1x0x1x
private theorem b63_r1x1x0x : hits 2603600 6509 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [] := by decide +kernel
private theorem b63_r1x1x1x : hits 2603600 84617 [(11,1),(7,1),(17,2),(5,2),(3,2)] = [] := by decide +kernel
private theorem b63_r1x1x : hits 2603600 6509 [(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [] := pairHits 2603600 6509 13 [(11,1),(7,1),(17,2),(5,2),(3,2)] [] [] b63_r1x1x0x b63_r1x1x1x
private theorem b63_r1x : hits 2603600 283 [(23,1),(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [849,1980] := pairHits 2603600 283 23 [(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] [849,1980] [] b63_r1x0x b63_r1x1x
private theorem b63_r : hits 2603600 1 [(283,1),(23,1),(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155,13,12,39,65,220,1104,91,90,272,143,1287,714,23,22,69,68,207,390,252,299,1495,849,1980] := pairHits 2603600 1 283 [(23,1),(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,17,16,51,50,153,84,2600,7,6,21,20,35,34,104,175,119,2023,11,10,33,99,55,275,560,935,77,230,1155,13,12,39,65,220,1104,91,90,272,143,1287,714,23,22,69,68,207,390,252,299,1495] [849,1980] b63_r0x b63_r1x
private theorem found63 : ∃ m, A225399 m = 63 := by
  apply certify 63 2603600 4 [(283,1),(23,1),(13,1),(11,1),(7,1),(17,2),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime283,prime23,prime13,prime11,prime7,prime17,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b63_r (by decide +kernel)

private theorem b64_r0x0x0x : hits 3273984 1 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143] := by decide +kernel
private theorem b64_r0x0x1x : hits 3273984 19 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [19,18,57,56,132,95,285,209,208,1044,3135] := by decide +kernel
private theorem b64_r0x0x : hits 3273984 1 [(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143,19,18,57,56,132,95,285,209,208,1044,3135] := pairHits 3273984 1 19 [(13,1),(11,1),(5,1),(7,2),(3,2)] [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143] [19,18,57,56,132,95,285,209,208,1044,3135] b64_r0x0x0x b64_r0x0x1x
private theorem b64_r0x1x0x : hits 3273984 29 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [29,28,87,260,608,144,319,1595,2639] := by decide +kernel
private theorem b64_r0x1x1x : hits 3273984 551 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [3856] := by decide +kernel
private theorem b64_r0x1x : hits 3273984 29 [(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [29,28,87,260,608,144,319,1595,2639,3856] := pairHits 3273984 29 19 [(13,1),(11,1),(5,1),(7,2),(3,2)] [29,28,87,260,608,144,319,1595,2639] [3856] b64_r0x1x0x b64_r0x1x1x
private theorem b64_r0x : hits 3273984 1 [(29,1),(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143,19,18,57,56,132,95,285,209,208,1044,3135,29,28,87,260,608,144,319,1595,2639,3856] := pairHits 3273984 1 29 [(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143,19,18,57,56,132,95,285,209,208,1044,3135] [29,28,87,260,608,144,319,1595,2639,3856] b64_r0x0x b64_r0x1x
private theorem b64_r1x0x0x : hits 3273984 241 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [240] := by decide +kernel
private theorem b64_r1x0x1x : hits 3273984 4579 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [] := by decide +kernel
private theorem b64_r1x0x : hits 3273984 241 [(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [240] := pairHits 3273984 241 19 [(13,1),(11,1),(5,1),(7,2),(3,2)] [240] [] b64_r1x0x0x b64_r1x0x1x
private theorem b64_r1x1x0x : hits 3273984 6989 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [34944] := by decide +kernel
private theorem b64_r1x1x1x : hits 3273984 132791 [(13,1),(11,1),(5,1),(7,2),(3,2)] = [] := by decide +kernel
private theorem b64_r1x1x : hits 3273984 6989 [(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [34944] := pairHits 3273984 6989 19 [(13,1),(11,1),(5,1),(7,2),(3,2)] [34944] [] b64_r1x1x0x b64_r1x1x1x
private theorem b64_r1x : hits 3273984 241 [(29,1),(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [240,34944] := pairHits 3273984 241 29 [(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] [240] [34944] b64_r1x0x b64_r1x1x
private theorem b64_r : hits 3273984 1 [(241,1),(29,1),(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143,19,18,57,56,132,95,285,209,208,1044,3135,29,28,87,260,608,144,319,1595,2639,3856,240,34944] := pairHits 3273984 1 241 [(29,1),(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)] [3,2,9,8,7,6,21,20,63,48,440,5,4,15,14,44,35,104,2204,11,10,32,98,77,76,231,55,494,384,13,12,39,38,116,90,637,65,64,195,455,143,19,18,57,56,132,95,285,209,208,1044,3135,29,28,87,260,608,144,319,1595,2639,3856] [240,34944] b64_r0x b64_r1x
private theorem found64 : ∃ m, A225399 m = 64 := by
  apply certify 64 3273984 8 [(241,1),(29,1),(19,1),(13,1),(11,1),(5,1),(7,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime241,prime29,prime19,prime13,prime11,prime5,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b64_r (by decide +kernel)

private theorem b65_r0x0x0x : hits 35850815 1 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079] := by decide +kernel
private theorem b65_r0x0x1x : hits 35850815 19 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [19,18,57,56,95,285,132,1728,209,208,1044] := by decide +kernel
private theorem b65_r0x0x : hits 35850815 1 [(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079,19,18,57,56,95,285,132,1728,209,208,1044] := pairHits 35850815 1 19 [(11,1),(7,1),(5,1),(13,2),(3,3)] [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079] [19,18,57,56,95,285,132,1728,209,208,1044] b65_r0x0x0x b65_r0x0x1x
private theorem b65_r0x1x0x : hits 35850815 29 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [29,28,87,260,377,144,608,2639,1014,319,1595] := by decide +kernel
private theorem b65_r0x1x1x : hits 35850815 551 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [] := by decide +kernel
private theorem b65_r0x1x : hits 35850815 29 [(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [29,28,87,260,377,144,608,2639,1014,319,1595] := pairHits 35850815 29 19 [(11,1),(7,1),(5,1),(13,2),(3,3)] [29,28,87,260,377,144,608,2639,1014,319,1595] [] b65_r0x1x0x b65_r0x1x1x
private theorem b65_r0x : hits 35850815 1 [(29,1),(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079,19,18,57,56,95,285,132,1728,209,208,1044,29,28,87,260,377,144,608,2639,1014,319,1595] := pairHits 35850815 1 29 [(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079,19,18,57,56,95,285,132,1728,209,208,1044] [29,28,87,260,377,144,608,2639,1014,319,1595] b65_r0x0x b65_r0x1x
private theorem b65_r1x0x0x : hits 35850815 20747 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [20747] := by decide +kernel
private theorem b65_r1x0x1x : hits 35850815 394193 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [] := by decide +kernel
private theorem b65_r1x0x : hits 35850815 20747 [(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [20747] := pairHits 35850815 20747 19 [(11,1),(7,1),(5,1),(13,2),(3,3)] [20747] [] b65_r1x0x0x b65_r1x0x1x
private theorem b65_r1x1x0x : hits 35850815 601663 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [] := by decide +kernel
private theorem b65_r1x1x1x : hits 35850815 11431597 [(11,1),(7,1),(5,1),(13,2),(3,3)] = [] := by decide +kernel
private theorem b65_r1x1x : hits 35850815 601663 [(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [] := pairHits 35850815 601663 19 [(11,1),(7,1),(5,1),(13,2),(3,3)] [] [] b65_r1x1x0x b65_r1x1x1x
private theorem b65_r1x : hits 35850815 20747 [(29,1),(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [20747] := pairHits 35850815 20747 29 [(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] [20747] [] b65_r1x0x b65_r1x1x
private theorem b65_r : hits 35850815 1 [(20747,1),(29,1),(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] = [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079,19,18,57,56,95,285,132,1728,209,208,1044,29,28,87,260,377,144,608,2639,1014,319,1595,20747] := pairHits 35850815 1 20747 [(29,1),(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)] [3,2,9,8,27,26,13,12,39,38,116,351,168,1520,5,4,15,14,44,65,64,7,6,21,20,63,189,90,35,104,455,11,10,32,143,55,54,494,77,76,231,2079,19,18,57,56,95,285,132,1728,209,208,1044,29,28,87,260,377,144,608,2639,1014,319,1595] [20747] b65_r0x b65_r1x
private theorem found65 : ∃ m, A225399 m = 65 := by
  apply certify 65 35850815 6 [(20747,1),(29,1),(19,1),(11,1),(7,1),(5,1),(13,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime20747,prime29,prime19,prime11,prime7,prime5,prime13,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b65_r (by decide +kernel)

private theorem b66_r0x0x0x0x : hits 8729720 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714] := by decide +kernel
private theorem b66_r0x0x0x1x : hits 8729720 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [17,51,153,152,84,2295,119,594,935,220] := by decide +kernel
private theorem b66_r0x0x0x : hits 8729720 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220] := pairHits 8729720 1 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714] [17,51,153,152,84,2295,119,594,935,220] b66_r0x0x0x0x b66_r0x0x0x1x
private theorem b66_r0x0x1x0x : hits 8729720 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,285,132,209,246] := by decide +kernel
private theorem b66_r0x0x1x1x : hits 8729720 323 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [10659] := by decide +kernel
private theorem b66_r0x0x1x : hits 8729720 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,285,132,209,246,10659] := pairHits 8729720 19 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [19,18,56,170,285,132,209,246] [10659] b66_r0x0x1x0x b66_r0x0x1x1x
private theorem b66_r0x0x : hits 8729720 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220,19,18,56,170,285,132,209,246,10659] := pairHits 8729720 1 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220] [19,18,56,170,285,132,209,246,10659] b66_r0x0x0x b66_r0x0x1x
private theorem b66_r0x1x0x0x : hits 8729720 41 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [41,40,204,615,286,2583,532] := by decide +kernel
private theorem b66_r0x1x0x1x : hits 8729720 697 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [2090] := by decide +kernel
private theorem b66_r0x1x0x : hits 8729720 41 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [41,40,204,615,286,2583,532,2090] := pairHits 8729720 41 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [41,40,204,615,286,2583,532] [2090] b66_r0x1x0x0x b66_r0x1x0x1x
private theorem b66_r0x1x1x0x : hits 8729720 779 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [779,8568] := by decide +kernel
private theorem b66_r0x1x1x1x : hits 8729720 13243 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r0x1x1x : hits 8729720 779 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [779,8568] := pairHits 8729720 779 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [779,8568] [] b66_r0x1x1x0x b66_r0x1x1x1x
private theorem b66_r0x1x : hits 8729720 41 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [41,40,204,615,286,2583,532,2090,779,8568] := pairHits 8729720 41 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [41,40,204,615,286,2583,532,2090] [779,8568] b66_r0x1x0x b66_r0x1x1x
private theorem b66_r0x : hits 8729720 1 [(41,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220,19,18,56,170,285,132,209,246,10659,41,40,204,615,286,2583,532,2090,779,8568] := pairHits 8729720 1 41 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220,19,18,56,170,285,132,209,246,10659] [41,40,204,615,286,2583,532,2090,779,8568] b66_r0x0x b66_r0x1x
private theorem b66_r1x0x0x0x : hits 8729720 5323 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x0x0x1x : hits 8729720 90491 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x0x0x : hits 8729720 5323 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 5323 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x0x0x0x b66_r1x0x0x1x
private theorem b66_r1x0x1x0x : hits 8729720 101137 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x0x1x1x : hits 8729720 1719329 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x0x1x : hits 8729720 101137 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 101137 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x0x1x0x b66_r1x0x1x1x
private theorem b66_r1x0x : hits 8729720 5323 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 5323 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x0x0x b66_r1x0x1x
private theorem b66_r1x1x0x0x : hits 8729720 218243 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x1x0x1x : hits 8729720 3710131 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x1x0x : hits 8729720 218243 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 218243 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x1x0x0x b66_r1x1x0x1x
private theorem b66_r1x1x1x0x : hits 8729720 4146617 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x1x1x1x : hits 8729720 70492489 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b66_r1x1x1x : hits 8729720 4146617 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 4146617 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x1x1x0x b66_r1x1x1x1x
private theorem b66_r1x1x : hits 8729720 218243 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 218243 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x1x0x b66_r1x1x1x
private theorem b66_r1x : hits 8729720 5323 [(41,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 8729720 5323 41 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b66_r1x0x b66_r1x1x
private theorem b66_r : hits 8729720 1 [(5323,1),(41,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220,19,18,56,170,285,132,209,246,10659,41,40,204,615,286,2583,532,2090,779,8568] := pairHits 8729720 1 5323 [(41,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,14,44,135,7,6,21,20,189,35,34,104,11,10,33,55,54,164,494,77,76,13,12,39,38,65,90,819,455,714,17,51,153,152,84,2295,119,594,935,220,19,18,56,170,285,132,209,246,10659,41,40,204,615,286,2583,532,2090,779,8568] [] b66_r0x b66_r1x
private theorem found66 : ∃ m, A225399 m = 66 := by
  apply certify 66 8729720 3 [(5323,1),(41,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime5323,prime41,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b66_r (by decide +kernel)

private theorem b67_r0x0x0x0x : hits 6683040 1 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104] := by decide +kernel
private theorem b67_r0x0x0x1x : hits 6683040 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [19,18,56,170,95,1196,246,322] := by decide +kernel
private theorem b67_r0x0x0x : hits 6683040 1 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322] := pairHits 6683040 1 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104] [19,18,56,170,95,1196,246,322] b67_r0x0x0x0x b67_r0x0x0x1x
private theorem b67_r0x0x1x0x : hits 6683040 23 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [23,69,68,207,114,160,390,2736] := by decide +kernel
private theorem b67_r0x0x1x1x : hits 6683040 437 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [1311,2184,3059] := by decide +kernel
private theorem b67_r0x0x1x : hits 6683040 23 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [23,69,68,207,114,160,390,2736,1311,2184,3059] := pairHits 6683040 23 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [23,69,68,207,114,160,390,2736] [1311,2184,3059] b67_r0x0x1x0x b67_r0x0x1x1x
private theorem b67_r0x0x : hits 6683040 1 [(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322,23,69,68,207,114,160,390,2736,1311,2184,3059] := pairHits 6683040 1 23 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322] [23,69,68,207,114,160,390,2736,1311,2184,3059] b67_r0x0x0x b67_r0x0x1x
private theorem b67_r0x1x0x0x : hits 6683040 41 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [41,40,368,204,287,2583,532,3730] := by decide +kernel
private theorem b67_r0x1x0x1x : hits 6683040 779 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [779] := by decide +kernel
private theorem b67_r0x1x0x : hits 6683040 41 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [41,40,368,204,287,2583,532,3730,779] := pairHits 6683040 41 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [41,40,368,204,287,2583,532,3730] [779] b67_r0x1x0x0x b67_r0x1x0x1x
private theorem b67_r0x1x1x0x : hits 6683040 943 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r0x1x1x1x : hits 6683040 17917 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r0x1x1x : hits 6683040 943 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := pairHits 6683040 943 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [] [] b67_r0x1x1x0x b67_r0x1x1x1x
private theorem b67_r0x1x : hits 6683040 41 [(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [41,40,368,204,287,2583,532,3730,779] := pairHits 6683040 41 23 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [41,40,368,204,287,2583,532,3730,779] [] b67_r0x1x0x b67_r0x1x1x
private theorem b67_r0x : hits 6683040 1 [(41,1),(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322,23,69,68,207,114,160,390,2736,1311,2184,3059,41,40,368,204,287,2583,532,3730,779] := pairHits 6683040 1 41 [(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322,23,69,68,207,114,160,390,2736,1311,2184,3059] [41,40,368,204,287,2583,532,3730,779] b67_r0x0x b67_r0x1x
private theorem b67_r1x0x0x0x : hits 6683040 373 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [1119] := by decide +kernel
private theorem b67_r1x0x0x1x : hits 6683040 7087 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x0x0x : hits 6683040 373 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [1119] := pairHits 6683040 373 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [1119] [] b67_r1x0x0x0x b67_r1x0x0x1x
private theorem b67_r1x0x1x0x : hits 6683040 8579 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x0x1x1x : hits 6683040 163001 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x0x1x : hits 6683040 8579 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := pairHits 6683040 8579 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [] [] b67_r1x0x1x0x b67_r1x0x1x1x
private theorem b67_r1x0x : hits 6683040 373 [(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [1119] := pairHits 6683040 373 23 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [1119] [] b67_r1x0x0x b67_r1x0x1x
private theorem b67_r1x1x0x0x : hits 6683040 15293 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x1x0x1x : hits 6683040 290567 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x1x0x : hits 6683040 15293 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := pairHits 6683040 15293 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [] [] b67_r1x1x0x0x b67_r1x1x0x1x
private theorem b67_r1x1x1x0x : hits 6683040 351739 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x1x1x1x : hits 6683040 6683041 [(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b67_r1x1x1x : hits 6683040 351739 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := pairHits 6683040 351739 19 [(17,1),(13,1),(7,1),(5,1),(3,3)] [] [] b67_r1x1x1x0x b67_r1x1x1x1x
private theorem b67_r1x1x : hits 6683040 15293 [(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [] := pairHits 6683040 15293 23 [(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [] [] b67_r1x1x0x b67_r1x1x1x
private theorem b67_r1x : hits 6683040 373 [(41,1),(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [1119] := pairHits 6683040 373 41 [(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [1119] [] b67_r1x0x b67_r1x1x
private theorem b67_r : hits 6683040 1 [(373,1),(41,1),(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322,23,69,68,207,114,160,390,2736,1311,2184,3059,41,40,368,204,287,2583,532,3730,779,1119] := pairHits 6683040 1 373 [(41,1),(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,135,7,6,20,189,35,34,104,13,12,39,38,91,90,272,819,455,17,16,51,152,459,84,2295,119,5967,1104,19,18,56,170,95,1196,246,322,23,69,68,207,114,160,390,2736,1311,2184,3059,41,40,368,204,287,2583,532,3730,779] [1119] b67_r0x b67_r1x
private theorem found67 : ∃ m, A225399 m = 67 := by
  apply certify 67 6683040 5 [(373,1),(41,1),(23,1),(19,1),(17,1),(13,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime373,prime41,prime23,prime19,prime17,prime13,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b67_r (by decide +kernel)

private theorem b68_r0x0x0x : hits 2454704 1 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044] := by decide +kernel
private theorem b68_r0x0x1x : hits 2454704 29 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [29,28,87,783,202,144,434,2232,1595,6060] := by decide +kernel
private theorem b68_r0x0x : hits 2454704 1 [(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044,29,28,87,783,202,144,434,2232,1595,6060] := pairHits 2454704 1 29 [(19,1),(11,1),(5,1),(7,2),(3,4)] [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044] [29,28,87,783,202,144,434,2232,1595,6060] b68_r0x0x0x b68_r0x0x1x
private theorem b68_r0x1x0x : hits 2454704 31 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [30,279,836,216,5858,1519,154,464,341,588,6479] := by decide +kernel
private theorem b68_r0x1x1x : hits 2454704 899 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [] := by decide +kernel
private theorem b68_r0x1x : hits 2454704 31 [(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [30,279,836,216,5858,1519,154,464,341,588,6479] := pairHits 2454704 31 29 [(19,1),(11,1),(5,1),(7,2),(3,4)] [30,279,836,216,5858,1519,154,464,341,588,6479] [] b68_r0x1x0x b68_r0x1x1x
private theorem b68_r0x : hits 2454704 1 [(31,1),(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044,29,28,87,783,202,144,434,2232,1595,6060,30,279,836,216,5858,1519,154,464,341,588,6479] := pairHits 2454704 1 31 [(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044,29,28,87,783,202,144,434,2232,1595,6060] [30,279,836,216,5858,1519,154,464,341,588,6479] b68_r0x0x b68_r0x1x
private theorem b68_r1x0x0x : hits 2454704 101 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [303,2727,504,3534] := by decide +kernel
private theorem b68_r1x0x1x : hits 2454704 2929 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [] := by decide +kernel
private theorem b68_r1x0x : hits 2454704 101 [(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [303,2727,504,3534] := pairHits 2454704 101 29 [(19,1),(11,1),(5,1),(7,2),(3,4)] [303,2727,504,3534] [] b68_r1x0x0x b68_r1x0x1x
private theorem b68_r1x1x0x : hits 2454704 3131 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [3131] := by decide +kernel
private theorem b68_r1x1x1x : hits 2454704 90799 [(19,1),(11,1),(5,1),(7,2),(3,4)] = [] := by decide +kernel
private theorem b68_r1x1x : hits 2454704 3131 [(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [3131] := pairHits 2454704 3131 29 [(19,1),(11,1),(5,1),(7,2),(3,4)] [3131] [] b68_r1x1x0x b68_r1x1x1x
private theorem b68_r1x : hits 2454704 101 [(31,1),(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [303,2727,504,3534,3131] := pairHits 2454704 101 31 [(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] [303,2727,504,3534] [3131] b68_r1x0x b68_r1x1x
private theorem b68_r : hits 2454704 1 [(101,1),(31,1),(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] = [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044,29,28,87,783,202,144,434,2232,1595,6060,30,279,836,216,5858,1519,154,464,341,588,6479,303,2727,504,3534,3131] := pairHits 2454704 1 101 [(31,1),(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)] [3,2,9,8,27,80,7,6,21,20,62,189,48,440,5,4,15,14,44,405,404,35,2204,11,10,98,76,231,539,1616,55,54,495,19,18,57,56,1539,132,930,209,1044,29,28,87,783,202,144,434,2232,1595,6060,30,279,836,216,5858,1519,154,464,341,588,6479] [303,2727,504,3534,3131] b68_r0x b68_r1x
private theorem found68 : ∃ m, A225399 m = 68 := by
  apply certify 68 2454704 4 [(101,1),(31,1),(29,1),(19,1),(11,1),(5,1),(7,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime101,prime31,prime29,prime19,prime11,prime5,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b68_r (by decide +kernel)

private theorem b69_r0x0x0x0x : hits 16031375360 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714] := by decide +kernel
private theorem b69_r0x0x0x1x : hits 16031375360 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [17,16,51,153,459,84,255,119,594,560,935,220,1104] := by decide +kernel
private theorem b69_r0x0x0x : hits 16031375360 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104] := pairHits 16031375360 1 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714] [17,16,51,153,459,84,255,119,594,560,935,220,1104] b69_r0x0x0x0x b69_r0x0x0x1x
private theorem b69_r0x0x1x0x : hits 16031375360 23 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [23,22,69,68,207,160,252,896,1495] := by decide +kernel
private theorem b69_r0x0x1x1x : hits 16031375360 391 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [390,3519,21504] := by decide +kernel
private theorem b69_r0x0x1x : hits 16031375360 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [23,22,69,68,207,160,252,896,1495,390,3519,21504] := pairHits 16031375360 23 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [23,22,69,68,207,160,252,896,1495] [390,3519,21504] b69_r0x0x1x0x b69_r0x0x1x1x
private theorem b69_r0x0x : hits 16031375360 1 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,160,252,896,1495,390,3519,21504] := pairHits 16031375360 1 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104] [23,22,69,68,207,160,252,896,1495,390,3519,21504] b69_r0x0x0x b69_r0x0x1x
private theorem b69_r0x1x0x0x : hits 16031375360 9601 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r0x1x0x1x : hits 16031375360 163217 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r0x1x0x : hits 16031375360 9601 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 9601 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r0x1x0x0x b69_r0x1x0x1x
private theorem b69_r0x1x1x0x : hits 16031375360 220823 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r0x1x1x1x : hits 16031375360 3753991 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r0x1x1x : hits 16031375360 220823 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 220823 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r0x1x1x0x b69_r0x1x1x1x
private theorem b69_r0x1x : hits 16031375360 9601 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 9601 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r0x1x0x b69_r0x1x1x
private theorem b69_r0x : hits 16031375360 1 [(9601,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,160,252,896,1495,390,3519,21504] := pairHits 16031375360 1 9601 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,160,252,896,1495,390,3519,21504] [] b69_r0x0x b69_r0x1x
private theorem b69_r1x0x0x0x : hits 16031375360 61843 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x0x0x1x : hits 16031375360 1051331 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x0x0x : hits 16031375360 61843 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 61843 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x0x0x0x b69_r1x0x0x1x
private theorem b69_r1x0x1x0x : hits 16031375360 1422389 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x0x1x1x : hits 16031375360 24180613 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x0x1x : hits 16031375360 1422389 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 1422389 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x0x1x0x b69_r1x0x1x1x
private theorem b69_r1x0x : hits 16031375360 61843 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 61843 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x0x0x b69_r1x0x1x
private theorem b69_r1x1x0x0x : hits 16031375360 593754643 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x1x0x1x : hits 16031375360 10093828931 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x1x0x : hits 16031375360 593754643 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 593754643 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x1x0x0x b69_r1x1x0x1x
private theorem b69_r1x1x1x0x : hits 16031375360 13656356789 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x1x1x1x : hits 16031375360 232158065413 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b69_r1x1x1x : hits 16031375360 13656356789 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 13656356789 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x1x1x0x b69_r1x1x1x1x
private theorem b69_r1x1x : hits 16031375360 593754643 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 593754643 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x1x0x b69_r1x1x1x
private theorem b69_r1x : hits 16031375360 61843 [(9601,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 16031375360 61843 9601 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b69_r1x0x b69_r1x1x
private theorem b69_r : hits 16031375360 1 [(61843,1),(9601,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,160,252,896,1495,390,3519,21504] := pairHits 16031375360 1 61843 [(9601,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,135,7,6,21,20,63,35,34,104,11,10,33,32,55,54,77,230,2079,384,13,12,39,351,65,64,91,90,272,4095,143,1287,714,17,16,51,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,160,252,896,1495,390,3519,21504] [] b69_r0x b69_r1x
private theorem found69 : ∃ m, A225399 m = 69 := by
  apply certify 69 16031375360 13 [(61843,1),(9601,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime61843,prime9601,prime23,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b69_r (by decide +kernel)

private theorem b70_r0x0x0x : hits 1467777024 1 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714] := by decide +kernel
private theorem b70_r0x0x1x : hits 1467777024 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [17,16,51,50,153,84,255,119,594,560,935,220,1105] := by decide +kernel
private theorem b70_r0x0x : hits 1467777024 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714,17,16,51,50,153,84,255,119,594,560,935,220,1105] := pairHits 1467777024 1 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714] [17,16,51,50,153,84,255,119,594,560,935,220,1105] b70_r0x0x0x b70_r0x0x1x
private theorem b70_r0x1x0x : hits 1467777024 79 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [79,78,237,6399,395,13824,3080] := by decide +kernel
private theorem b70_r0x1x1x : hits 1467777024 1343 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [1343] := by decide +kernel
private theorem b70_r0x1x : hits 1467777024 79 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [79,78,237,6399,395,13824,3080,1343] := pairHits 1467777024 79 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [79,78,237,6399,395,13824,3080] [1343] b70_r0x1x0x b70_r0x1x1x
private theorem b70_r0x : hits 1467777024 1 [(79,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714,17,16,51,50,153,84,255,119,594,560,935,220,1105,79,78,237,6399,395,13824,3080,1343] := pairHits 1467777024 1 79 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714,17,16,51,50,153,84,255,119,594,560,935,220,1105] [79,78,237,6399,395,13824,3080,1343] b70_r0x0x b70_r0x1x
private theorem b70_r1x0x0x : hits 1467777024 24151 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b70_r1x0x1x : hits 1467777024 410567 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b70_r1x0x : hits 1467777024 24151 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 1467777024 24151 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b70_r1x0x0x b70_r1x0x1x
private theorem b70_r1x1x0x : hits 1467777024 1907929 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b70_r1x1x1x : hits 1467777024 32434793 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b70_r1x1x : hits 1467777024 1907929 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 1467777024 1907929 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b70_r1x1x0x b70_r1x1x1x
private theorem b70_r1x : hits 1467777024 24151 [(79,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 1467777024 24151 79 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b70_r1x0x b70_r1x1x
private theorem b70_r : hits 1467777024 1 [(24151,1),(79,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714,17,16,51,50,153,84,255,119,594,560,935,220,1105,79,78,237,6399,395,13824,3080,1343] := pairHits 1467777024 1 24151 [(79,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,315,175,11,10,33,32,99,55,54,77,2079,384,13,12,39,351,350,65,64,324,90,272,4095,143,714,17,16,51,50,153,84,255,119,594,560,935,220,1105,79,78,237,6399,395,13824,3080,1343] [] b70_r0x b70_r1x
private theorem found70 : ∃ m, A225399 m = 70 := by
  apply certify 70 1467777024 15 [(24151,1),(79,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime24151,prime79,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b70_r (by decide +kernel)

private theorem b71_r0x0x0x0x : hits 18002880 1 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455] := by decide +kernel
private theorem b71_r0x0x0x1x : hits 18002880 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [17,16,51,152,143259,84,119,1785,4640] := by decide +kernel
private theorem b71_r0x0x0x : hits 18002880 1 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640] := pairHits 18002880 1 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455] [17,16,51,152,143259,84,119,1785,4640] b71_r0x0x0x0x b71_r0x0x0x1x
private theorem b71_r0x0x1x0x : hits 18002880 19 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [19,18,57,56,170,1007,95,94,741] := by decide +kernel
private theorem b71_r0x0x1x1x : hits 18002880 323 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [2261] := by decide +kernel
private theorem b71_r0x0x1x : hits 18002880 19 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [19,18,57,56,170,1007,95,94,741,2261] := pairHits 18002880 19 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [19,18,57,56,170,1007,95,94,741] [2261] b71_r0x0x1x0x b71_r0x0x1x1x
private theorem b71_r0x0x : hits 18002880 1 [(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640,19,18,57,56,170,1007,95,94,741,2261] := pairHits 18002880 1 19 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640] [19,18,57,56,170,1007,95,94,741,2261] b71_r0x0x0x b71_r0x0x1x
private theorem b71_r0x1x0x0x : hits 18002880 29 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [29,28,260,13832,144,203,608,376,3392] := by decide +kernel
private theorem b71_r0x1x0x1x : hits 18002880 493 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [493] := by decide +kernel
private theorem b71_r0x1x0x : hits 18002880 29 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [29,28,260,13832,144,203,608,376,3392,493] := pairHits 18002880 29 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [29,28,260,13832,144,203,608,376,3392] [493] b71_r0x1x0x0x b71_r0x1x0x1x
private theorem b71_r0x1x1x0x : hits 18002880 551 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [2755] := by decide +kernel
private theorem b71_r0x1x1x1x : hits 18002880 9367 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [] := by decide +kernel
private theorem b71_r0x1x1x : hits 18002880 551 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [2755] := pairHits 18002880 551 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [2755] [] b71_r0x1x1x0x b71_r0x1x1x1x
private theorem b71_r0x1x : hits 18002880 29 [(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [29,28,260,13832,144,203,608,376,3392,493,2755] := pairHits 18002880 29 19 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [29,28,260,13832,144,203,608,376,3392,493] [2755] b71_r0x1x0x b71_r0x1x1x
private theorem b71_r0x : hits 18002880 1 [(29,1),(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640,19,18,57,56,170,1007,95,94,741,2261,29,28,260,13832,144,203,608,376,3392,493,2755] := pairHits 18002880 1 29 [(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640,19,18,57,56,170,1007,95,94,741,2261] [29,28,260,13832,144,203,608,376,3392,493,2755] b71_r0x0x b71_r0x1x
private theorem b71_r1x0x0x0x : hits 18002880 47 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [47,140,423,234,987,986,611] := by decide +kernel
private theorem b71_r1x0x0x1x : hits 18002880 799 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [798] := by decide +kernel
private theorem b71_r1x0x0x : hits 18002880 47 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [47,140,423,234,987,986,611,798] := pairHits 18002880 47 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [47,140,423,234,987,986,611] [798] b71_r1x0x0x0x b71_r1x0x0x1x
private theorem b71_r1x0x1x0x : hits 18002880 893 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [47328] := by decide +kernel
private theorem b71_r1x0x1x1x : hits 18002880 15181 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [] := by decide +kernel
private theorem b71_r1x0x1x : hits 18002880 893 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [47328] := pairHits 18002880 893 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [47328] [] b71_r1x0x1x0x b71_r1x0x1x1x
private theorem b71_r1x0x : hits 18002880 47 [(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [47,140,423,234,987,986,611,798,47328] := pairHits 18002880 47 19 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [47,140,423,234,987,986,611,798] [47328] b71_r1x0x0x b71_r1x0x1x
private theorem b71_r1x1x0x0x : hits 18002880 1363 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [9540] := by decide +kernel
private theorem b71_r1x1x0x1x : hits 18002880 23171 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [] := by decide +kernel
private theorem b71_r1x1x0x : hits 18002880 1363 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [9540] := pairHits 18002880 1363 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [9540] [] b71_r1x1x0x0x b71_r1x1x0x1x
private theorem b71_r1x1x1x0x : hits 18002880 25897 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [] := by decide +kernel
private theorem b71_r1x1x1x1x : hits 18002880 440249 [(13,1),(7,1),(5,1),(53,2),(3,2)] = [] := by decide +kernel
private theorem b71_r1x1x1x : hits 18002880 25897 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [] := pairHits 18002880 25897 17 [(13,1),(7,1),(5,1),(53,2),(3,2)] [] [] b71_r1x1x1x0x b71_r1x1x1x1x
private theorem b71_r1x1x : hits 18002880 1363 [(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [9540] := pairHits 18002880 1363 19 [(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [9540] [] b71_r1x1x0x b71_r1x1x1x
private theorem b71_r1x : hits 18002880 47 [(29,1),(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [47,140,423,234,987,986,611,798,47328,9540] := pairHits 18002880 47 29 [(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [47,140,423,234,987,986,611,798,47328] [9540] b71_r1x0x b71_r1x1x
private theorem b71_r : hits 18002880 1 [(47,1),(29,1),(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] = [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640,19,18,57,56,170,1007,95,94,741,2261,29,28,260,13832,144,203,608,376,3392,493,2755,47,140,423,234,987,986,611,798,47328,9540] := pairHits 18002880 1 47 [(29,1),(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)] [3,2,9,8,52,159,476,5,4,15,14,265,7,6,20,63,35,34,105,104,1855,13,12,39,38,116,64,10335,90,272,455,17,16,51,152,143259,84,119,1785,4640,19,18,57,56,170,1007,95,94,741,2261,29,28,260,13832,144,203,608,376,3392,493,2755] [47,140,423,234,987,986,611,798,47328,9540] b71_r0x b71_r1x
private theorem found71 : ∃ m, A225399 m = 71 := by
  apply certify 71 18002880 6 [(47,1),(29,1),(19,1),(17,1),(13,1),(7,1),(5,1),(53,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime47,prime29,prime19,prime17,prime13,prime7,prime5,prime53,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b71_r (by decide +kernel)

private theorem b72_r0x0x0x0x : hits 6868575 1 [(11,1),(7,3),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76] := by decide +kernel
private theorem b72_r0x0x0x1x : hits 6868575 13 [(11,1),(7,3),(5,2),(3,2)] = [13,12,39,38,65,195,2925,90,455,143,3002] := by decide +kernel
private theorem b72_r0x0x0x : hits 6868575 1 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002] := pairHits 6868575 1 13 [(11,1),(7,3),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76] [13,12,39,38,65,195,2925,90,455,143,3002] b72_r0x0x0x0x b72_r0x0x0x1x
private theorem b72_r0x0x1x0x : hits 6868575 19 [(11,1),(7,3),(5,2),(3,2)] = [19,18,56,95,285,474,1424,132,399,209,208] := by decide +kernel
private theorem b72_r0x0x1x1x : hits 6868575 247 [(11,1),(7,3),(5,2),(3,2)] = [6174] := by decide +kernel
private theorem b72_r0x0x1x : hits 6868575 19 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [19,18,56,95,285,474,1424,132,399,209,208,6174] := pairHits 6868575 19 13 [(11,1),(7,3),(5,2),(3,2)] [19,18,56,95,285,474,1424,132,399,209,208] [6174] b72_r0x0x1x0x b72_r0x0x1x1x
private theorem b72_r0x0x : hits 6868575 1 [(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002,19,18,56,95,285,474,1424,132,399,209,208,6174] := pairHits 6868575 1 19 [(13,1),(11,1),(7,3),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002] [19,18,56,95,285,474,1424,132,399,209,208,6174] b72_r0x0x0x b72_r0x0x1x
private theorem b72_r0x1x0x0x : hits 6868575 79 [(11,1),(7,3),(5,2),(3,2)] = [79,78,711,395,1975,13034] := by decide +kernel
private theorem b72_r0x1x0x1x : hits 6868575 1027 [(11,1),(7,3),(5,2),(3,2)] = [3080] := by decide +kernel
private theorem b72_r0x1x0x : hits 6868575 79 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [79,78,711,395,1975,13034,3080] := pairHits 6868575 79 13 [(11,1),(7,3),(5,2),(3,2)] [79,78,711,395,1975,13034] [3080] b72_r0x1x0x0x b72_r0x1x0x1x
private theorem b72_r0x1x1x0x : hits 6868575 1501 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r0x1x1x1x : hits 6868575 19513 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r0x1x1x : hits 6868575 1501 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [] := pairHits 6868575 1501 13 [(11,1),(7,3),(5,2),(3,2)] [] [] b72_r0x1x1x0x b72_r0x1x1x1x
private theorem b72_r0x1x : hits 6868575 79 [(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [79,78,711,395,1975,13034,3080] := pairHits 6868575 79 19 [(13,1),(11,1),(7,3),(5,2),(3,2)] [79,78,711,395,1975,13034,3080] [] b72_r0x1x0x b72_r0x1x1x
private theorem b72_r0x : hits 6868575 1 [(79,1),(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002,19,18,56,95,285,474,1424,132,399,209,208,6174,79,78,711,395,1975,13034,3080] := pairHits 6868575 1 79 [(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002,19,18,56,95,285,474,1424,132,399,209,208,6174] [79,78,711,395,1975,13034,3080] b72_r0x0x b72_r0x1x
private theorem b72_r1x0x0x0x : hits 6868575 89 [(11,1),(7,3),(5,2),(3,2)] = [89,88,266,800,4004,623,979] := by decide +kernel
private theorem b72_r1x0x0x1x : hits 6868575 1157 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x0x0x : hits 6868575 89 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [89,88,266,800,4004,623,979] := pairHits 6868575 89 13 [(11,1),(7,3),(5,2),(3,2)] [89,88,266,800,4004,623,979] [] b72_r1x0x0x0x b72_r1x0x0x1x
private theorem b72_r1x0x1x0x : hits 6868575 1691 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x0x1x1x : hits 6868575 21983 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x0x1x : hits 6868575 1691 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [] := pairHits 6868575 1691 13 [(11,1),(7,3),(5,2),(3,2)] [] [] b72_r1x0x1x0x b72_r1x0x1x1x
private theorem b72_r1x0x : hits 6868575 89 [(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [89,88,266,800,4004,623,979] := pairHits 6868575 89 19 [(13,1),(11,1),(7,3),(5,2),(3,2)] [89,88,266,800,4004,623,979] [] b72_r1x0x0x b72_r1x0x1x
private theorem b72_r1x1x0x0x : hits 6868575 7031 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x1x0x1x : hits 6868575 91403 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x1x0x : hits 6868575 7031 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [] := pairHits 6868575 7031 13 [(11,1),(7,3),(5,2),(3,2)] [] [] b72_r1x1x0x0x b72_r1x1x0x1x
private theorem b72_r1x1x1x0x : hits 6868575 133589 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x1x1x1x : hits 6868575 1736657 [(11,1),(7,3),(5,2),(3,2)] = [] := by decide +kernel
private theorem b72_r1x1x1x : hits 6868575 133589 [(13,1),(11,1),(7,3),(5,2),(3,2)] = [] := pairHits 6868575 133589 13 [(11,1),(7,3),(5,2),(3,2)] [] [] b72_r1x1x1x0x b72_r1x1x1x1x
private theorem b72_r1x1x : hits 6868575 7031 [(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [] := pairHits 6868575 7031 19 [(13,1),(11,1),(7,3),(5,2),(3,2)] [] [] b72_r1x1x0x b72_r1x1x1x
private theorem b72_r1x : hits 6868575 89 [(79,1),(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [89,88,266,800,4004,623,979] := pairHits 6868575 89 79 [(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] [89,88,266,800,4004,623,979] [] b72_r1x0x b72_r1x1x
private theorem b72_r : hits 6868575 1 [(89,1),(79,1),(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002,19,18,56,95,285,474,1424,132,399,209,208,6174,79,78,711,395,1975,13034,3080,89,88,266,800,4004,623,979] := pairHits 6868575 1 89 [(79,1),(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,75,224,7,6,21,20,35,104,315,175,49,48,440,342,1715,11,10,32,99,98,55,494,77,76,13,12,39,38,65,195,2925,90,455,143,3002,19,18,56,95,285,474,1424,132,399,209,208,6174,79,78,711,395,1975,13034,3080] [89,88,266,800,4004,623,979] b72_r0x b72_r1x
private theorem found72 : ∃ m, A225399 m = 72 := by
  apply certify 72 6868575 5 [(89,1),(79,1),(19,1),(13,1),(11,1),(7,3),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime89,prime79,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b72_r (by decide +kernel)

private theorem b73_r0x0x0x0x : hits 2029104 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143] := by decide +kernel
private theorem b73_r0x0x0x1x : hits 2029104 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,285,854,132,209,208,5642,1463,247,741] := by decide +kernel
private theorem b73_r0x0x0x : hits 2029104 1 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741] := pairHits 2029104 1 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143] [19,18,56,285,854,132,209,208,5642,1463,247,741] b73_r0x0x0x0x b73_r0x0x0x1x
private theorem b73_r0x0x1x0x : hits 2029104 31 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [30,279,836,155,154,216,341,2014] := by decide +kernel
private theorem b73_r0x0x1x1x : hits 2029104 589 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r0x0x1x : hits 2029104 31 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [30,279,836,155,154,216,341,2014] := pairHits 2029104 31 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [30,279,836,155,154,216,341,2014] [] b73_r0x0x1x0x b73_r0x0x1x1x
private theorem b73_r0x0x : hits 2029104 1 [(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741,30,279,836,155,154,216,341,2014] := pairHits 2029104 1 31 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741] [30,279,836,155,154,216,341,2014] b73_r0x0x0x b73_r0x0x1x
private theorem b73_r0x1x0x0x : hits 2029104 53 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [53,52,1430,265,264,371] := by decide +kernel
private theorem b73_r0x1x0x1x : hits 2029104 1007 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [1007,63440] := by decide +kernel
private theorem b73_r0x1x0x : hits 2029104 53 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [53,52,1430,265,264,371,1007,63440] := pairHits 2029104 53 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [53,52,1430,265,264,371] [1007,63440] b73_r0x1x0x0x b73_r0x1x0x1x
private theorem b73_r0x1x1x0x : hits 2029104 1643 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r0x1x1x1x : hits 2029104 31217 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r0x1x1x : hits 2029104 1643 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 2029104 1643 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b73_r0x1x1x0x b73_r0x1x1x1x
private theorem b73_r0x1x : hits 2029104 53 [(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [53,52,1430,265,264,371,1007,63440] := pairHits 2029104 53 31 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [53,52,1430,265,264,371,1007,63440] [] b73_r0x1x0x b73_r0x1x1x
private theorem b73_r0x : hits 2029104 1 [(53,1),(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741,30,279,836,155,154,216,341,2014,53,52,1430,265,264,371,1007,63440] := pairHits 2029104 1 53 [(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741,30,279,836,155,154,216,341,2014] [53,52,1430,265,264,371,1007,63440] b73_r0x0x b73_r0x1x
private theorem b73_r1x0x0x0x : hits 2029104 61 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [61,60,182,304,2013,792] := by decide +kernel
private theorem b73_r1x0x0x1x : hits 2029104 1159 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r1x0x0x : hits 2029104 61 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [61,60,182,304,2013,792] := pairHits 2029104 61 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [61,60,182,304,2013,792] [] b73_r1x0x0x0x b73_r1x0x0x1x
private theorem b73_r1x0x1x0x : hits 2029104 1891 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [1890] := by decide +kernel
private theorem b73_r1x0x1x1x : hits 2029104 35929 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r1x0x1x : hits 2029104 1891 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [1890] := pairHits 2029104 1891 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [1890] [] b73_r1x0x1x0x b73_r1x0x1x1x
private theorem b73_r1x0x : hits 2029104 61 [(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [61,60,182,304,2013,792,1890] := pairHits 2029104 61 31 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [61,60,182,304,2013,792] [1890] b73_r1x0x0x b73_r1x0x1x
private theorem b73_r1x1x0x0x : hits 2029104 3233 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r1x1x0x1x : hits 2029104 61427 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r1x1x0x : hits 2029104 3233 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 2029104 3233 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b73_r1x1x0x0x b73_r1x1x0x1x
private theorem b73_r1x1x1x0x : hits 2029104 100223 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r1x1x1x1x : hits 2029104 1904237 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b73_r1x1x1x : hits 2029104 100223 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 2029104 100223 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b73_r1x1x1x0x b73_r1x1x1x1x
private theorem b73_r1x1x : hits 2029104 3233 [(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 2029104 3233 31 [(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b73_r1x1x0x b73_r1x1x1x
private theorem b73_r1x : hits 2029104 61 [(53,1),(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [61,60,182,304,2013,792,1890] := pairHits 2029104 61 53 [(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [61,60,182,304,2013,792,1890] [] b73_r1x0x b73_r1x1x
private theorem b73_r : hits 2029104 1 [(61,1),(53,1),(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741,30,279,836,155,154,216,341,2014,53,52,1430,265,264,371,1007,63440,61,60,182,304,2013,792,1890] := pairHits 2029104 1 61 [(53,1),(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,7,6,21,20,62,189,35,105,104,11,10,55,54,495,494,1484,77,76,13,12,39,38,65,90,455,1364,143,19,18,56,285,854,132,209,208,5642,1463,247,741,30,279,836,155,154,216,341,2014,53,52,1430,265,264,371,1007,63440] [61,60,182,304,2013,792,1890] b73_r0x b73_r1x
private theorem found73 : ∃ m, A225399 m = 73 := by
  apply certify 73 2029104 4 [(61,1),(53,1),(31,1),(19,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime61,prime53,prime31,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b73_r (by decide +kernel)

private theorem b74_r0x0x0x : hits 30187520 1 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639] := by decide +kernel
private theorem b74_r0x0x1x : hits 30187520 31 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [31,30,279,155,154,464,1023,402,2015,49445] := by decide +kernel
private theorem b74_r0x0x : hits 30187520 1 [(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639,31,30,279,155,154,464,1023,402,2015,49445] := pairHits 30187520 1 31 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639] [31,30,279,155,154,464,1023,402,2015,49445] b74_r0x0x0x b74_r0x0x1x
private theorem b74_r0x1x0x : hits 30187520 41 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [41,40,123,615,287,286,4059] := by decide +kernel
private theorem b74_r0x1x1x : hits 30187520 1271 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [11439] := by decide +kernel
private theorem b74_r0x1x : hits 30187520 41 [(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [41,40,123,615,287,286,4059,11439] := pairHits 30187520 41 31 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [41,40,123,615,287,286,4059] [11439] b74_r0x1x0x b74_r0x1x1x
private theorem b74_r0x : hits 30187520 1 [(41,1),(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639,31,30,279,155,154,464,1023,402,2015,49445,41,40,123,615,287,286,4059,11439] := pairHits 30187520 1 41 [(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639,31,30,279,155,154,464,1023,402,2015,49445] [41,40,123,615,287,286,4059,11439] b74_r0x0x b74_r0x1x
private theorem b74_r1x0x0x : hits 30187520 67 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [66,335,3015,468,1407,737,870] := by decide +kernel
private theorem b74_r1x0x1x : hits 30187520 2077 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b74_r1x0x : hits 30187520 67 [(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [66,335,3015,468,1407,737,870] := pairHits 30187520 67 31 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [66,335,3015,468,1407,737,870] [] b74_r1x0x0x b74_r1x0x1x
private theorem b74_r1x1x0x : hits 30187520 2747 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [35711] := by decide +kernel
private theorem b74_r1x1x1x : hits 30187520 85157 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b74_r1x1x : hits 30187520 2747 [(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [35711] := pairHits 30187520 2747 31 [(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [35711] [] b74_r1x1x0x b74_r1x1x1x
private theorem b74_r1x : hits 30187520 67 [(41,1),(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [66,335,3015,468,1407,737,870,35711] := pairHits 30187520 67 41 [(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [66,335,3015,468,1407,737,870] [35711] b74_r1x0x b74_r1x1x
private theorem b74_r : hits 30187520 1 [(67,1),(41,1),(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639,31,30,279,155,154,464,1023,402,2015,49445,41,40,123,615,287,286,4059,11439,66,335,3015,468,1407,737,870,35711] := pairHits 30187520 1 67 [(41,1),(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,44,7,6,21,20,63,62,35,104,11,10,32,55,164,495,77,231,384,13,12,39,116,65,64,90,819,1364,4095,143,2144,29,28,87,260,144,434,319,2870,2232,2639,31,30,279,155,154,464,1023,402,2015,49445,41,40,123,615,287,286,4059,11439] [66,335,3015,468,1407,737,870,35711] b74_r0x b74_r1x
private theorem found74 : ∃ m, A225399 m = 74 := by
  apply certify 74 30187520 13 [(67,1),(41,1),(31,1),(29,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime67,prime41,prime31,prime29,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b74_r (by decide +kernel)

private theorem b75_r0x0x0x : hits 4798079 1 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714] := by decide +kernel
private theorem b75_r0x0x1x : hits 4798079 17 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [17,16,51,153,119,356,832,220,4640,84,560,935] := by decide +kernel
private theorem b75_r0x0x : hits 4798079 1 [(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714,17,16,51,153,119,356,832,220,4640,84,560,935] := pairHits 4798079 1 17 [(11,1),(5,1),(13,2),(7,2),(3,2)] [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714] [17,16,51,153,119,356,832,220,4640,84,560,935] b75_r0x0x0x b75_r0x0x1x
private theorem b75_r0x1x0x : hits 4798079 29 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [29,28,87,260,203,2639,144,1014,319] := by decide +kernel
private theorem b75_r0x1x1x : hits 4798079 493 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [6408,2464] := by decide +kernel
private theorem b75_r0x1x : hits 4798079 29 [(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [29,28,87,260,203,2639,144,1014,319,6408,2464] := pairHits 4798079 29 17 [(11,1),(5,1),(13,2),(7,2),(3,2)] [29,28,87,260,203,2639,144,1014,319] [6408,2464] b75_r0x1x0x b75_r0x1x1x
private theorem b75_r0x : hits 4798079 1 [(29,1),(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714,17,16,51,153,119,356,832,220,4640,84,560,935,29,28,87,260,203,2639,144,1014,319,6408,2464] := pairHits 4798079 1 29 [(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714,17,16,51,153,119,356,832,220,4640,84,560,935] [29,28,87,260,203,2639,144,1014,319,6408,2464] b75_r0x0x b75_r0x1x
private theorem b75_r1x0x0x : hits 4798079 89 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [89,88,623,1869,4004,979,4895] := by decide +kernel
private theorem b75_r1x0x1x : hits 4798079 1513 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [] := by decide +kernel
private theorem b75_r1x0x : hits 4798079 89 [(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [89,88,623,1869,4004,979,4895] := pairHits 4798079 89 17 [(11,1),(5,1),(13,2),(7,2),(3,2)] [89,88,623,1869,4004,979,4895] [] b75_r1x0x0x b75_r1x0x1x
private theorem b75_r1x1x0x : hits 4798079 2581 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [28391] := by decide +kernel
private theorem b75_r1x1x1x : hits 4798079 43877 [(11,1),(5,1),(13,2),(7,2),(3,2)] = [] := by decide +kernel
private theorem b75_r1x1x : hits 4798079 2581 [(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [28391] := pairHits 4798079 2581 17 [(11,1),(5,1),(13,2),(7,2),(3,2)] [28391] [] b75_r1x1x0x b75_r1x1x1x
private theorem b75_r1x : hits 4798079 89 [(29,1),(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [89,88,623,1869,4004,979,4895,28391] := pairHits 4798079 89 29 [(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] [89,88,623,1869,4004,979,4895] [28391] b75_r1x0x b75_r1x1x
private theorem b75_r : hits 4798079 1 [(89,1),(29,1),(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] = [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714,17,16,51,153,119,356,832,220,4640,84,560,935,29,28,87,260,203,2639,144,1014,319,6408,2464,89,88,623,1869,4004,979,4895,28391] := pairHits 4798079 1 89 [(29,1),(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)] [3,2,9,8,7,6,21,20,63,48,441,440,13,12,39,116,90,272,637,169,168,5,4,15,14,44,35,34,104,65,64,195,5915,11,10,33,32,98,77,231,143,55,384,714,17,16,51,153,119,356,832,220,4640,84,560,935,29,28,87,260,203,2639,144,1014,319,6408,2464] [89,88,623,1869,4004,979,4895,28391] b75_r0x b75_r1x
private theorem found75 : ∃ m, A225399 m = 75 := by
  apply certify 75 4798079 7 [(89,1),(29,1),(17,1),(11,1),(5,1),(13,2),(7,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime89,prime29,prime17,prime11,prime5,prime13,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b75_r (by decide +kernel)

private theorem b76_r0x0x0x0x : hits 538137600 1 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024] := by decide +kernel
private theorem b76_r0x0x0x1x : hits 538137600 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [16,84,119,832,51,50,255,1275,1274,560,220,1104,4640] := by decide +kernel
private theorem b76_r0x0x0x : hits 538137600 1 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640] := pairHits 538137600 1 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024] [16,84,119,832,51,50,255,1275,1274,560,220,1104,4640] b76_r0x0x0x0x b76_r0x0x0x1x
private theorem b76_r0x0x1x0x : hits 538137600 23 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [23,22,115,160,69,68,299,1495,896] := by decide +kernel
private theorem b76_r0x0x1x1x : hits 538137600 391 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [391,390,21504] := by decide +kernel
private theorem b76_r0x0x1x : hits 538137600 23 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [23,22,115,160,69,68,299,1495,896,391,390,21504] := pairHits 538137600 23 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [23,22,115,160,69,68,299,1495,896] [391,390,21504] b76_r0x0x1x0x b76_r0x0x1x1x
private theorem b76_r0x0x : hits 538137600 1 [(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640,23,22,115,160,69,68,299,1495,896,391,390,21504] := pairHits 538137600 1 23 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640] [23,22,115,160,69,68,299,1495,896,391,390,21504] b76_r0x0x0x b76_r0x0x1x
private theorem b76_r0x1x0x0x : hits 538137600 29 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [29,28,203,87,2175,319,4784,2639] := by decide +kernel
private theorem b76_r0x1x0x1x : hits 538137600 493 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [2464,3450] := by decide +kernel
private theorem b76_r0x1x0x : hits 538137600 29 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [29,28,203,87,2175,319,4784,2639,2464,3450] := pairHits 538137600 29 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [29,28,203,87,2175,319,4784,2639] [2464,3450] b76_r0x1x0x0x b76_r0x1x0x1x
private theorem b76_r0x1x1x0x : hits 538137600 667 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [2001] := by decide +kernel
private theorem b76_r0x1x1x1x : hits 538137600 11339 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r0x1x1x : hits 538137600 667 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [2001] := pairHits 538137600 667 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [2001] [] b76_r0x1x1x0x b76_r0x1x1x1x
private theorem b76_r0x1x : hits 538137600 29 [(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [29,28,203,87,2175,319,4784,2639,2464,3450,2001] := pairHits 538137600 29 23 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [29,28,203,87,2175,319,4784,2639,2464,3450] [2001] b76_r0x1x0x b76_r0x1x1x
private theorem b76_r0x : hits 538137600 1 [(29,1),(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640,23,22,115,160,69,68,299,1495,896,391,390,21504,29,28,203,87,2175,319,4784,2639,2464,3450,2001] := pairHits 538137600 1 29 [(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640,23,22,115,160,69,68,299,1495,896,391,390,21504] [29,28,203,87,2175,319,4784,2639,2464,3450,2001] b76_r0x0x b76_r0x1x
private theorem b76_r1x0x0x0x : hits 538137600 47459 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x0x0x1x : hits 538137600 806803 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x0x0x : hits 538137600 47459 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 47459 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x0x0x0x b76_r1x0x0x1x
private theorem b76_r1x0x1x0x : hits 538137600 1091557 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x0x1x1x : hits 538137600 18556469 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x0x1x : hits 538137600 1091557 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 1091557 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x0x1x0x b76_r1x0x1x1x
private theorem b76_r1x0x : hits 538137600 47459 [(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 47459 23 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x0x0x b76_r1x0x1x
private theorem b76_r1x1x0x0x : hits 538137600 1376311 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x1x0x1x : hits 538137600 23397287 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x1x0x : hits 538137600 1376311 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 1376311 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x1x0x0x b76_r1x1x0x1x
private theorem b76_r1x1x1x0x : hits 538137600 31655153 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x1x1x1x : hits 538137600 538137601 [(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := by decide +kernel
private theorem b76_r1x1x1x : hits 538137600 31655153 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 31655153 17 [(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x1x1x0x b76_r1x1x1x1x
private theorem b76_r1x1x : hits 538137600 1376311 [(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 1376311 23 [(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x1x0x b76_r1x1x1x
private theorem b76_r1x : hits 538137600 47459 [(29,1),(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [] := pairHits 538137600 47459 29 [(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [] [] b76_r1x0x b76_r1x1x
private theorem b76_r : hits 538137600 1 [(47459,1),(29,1),(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] = [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640,23,22,115,160,69,68,299,1495,896,391,390,21504,29,28,203,87,2175,319,4784,2639,2464,3450,2001] := pairHits 538137600 1 47459 [(29,1),(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)] [5,4,25,24,7,6,34,175,174,49,48,3,2,15,14,21,20,104,735,11,10,55,275,77,384,33,32,231,230,13,12,65,64,91,637,39,195,272,714,25024,16,84,119,832,51,50,255,1275,1274,560,220,1104,4640,23,22,115,160,69,68,299,1495,896,391,390,21504,29,28,203,87,2175,319,4784,2639,2464,3450,2001] [] b76_r0x b76_r1x
private theorem found76 : ∃ m, A225399 m = 76 := by
  apply certify 76 538137600 10 [(47459,1),(29,1),(23,1),(17,1),(13,1),(11,1),(3,1),(7,2),(5,2)]
  · simp only [List.all_cons,List.all_nil,prime47459,prime29,prime23,prime17,prime13,prime11,prime3,prime7,prime5,Bool.and_true]
  · decide +kernel
  · exact checkedCard b76_r (by decide +kernel)

private theorem b77_r0x0x0x0x : hits 2821455 1 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009] := by decide +kernel
private theorem b77_r0x0x0x1x : hits 2821455 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [17,16,51,153,220,84,1104,119,560,935] := by decide +kernel
private theorem b77_r0x0x0x : hits 2821455 1 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935] := pairHits 2821455 1 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009] [17,16,51,153,220,84,1104,119,560,935] b77_r0x0x0x0x b77_r0x0x0x1x
private theorem b77_r0x0x1x0x : hits 2821455 23 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [23,22,69,68,207,11660,1495,252] := by decide +kernel
private theorem b77_r0x0x1x1x : hits 2821455 391 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [390] := by decide +kernel
private theorem b77_r0x0x1x : hits 2821455 23 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [23,22,69,68,207,11660,1495,252,390] := pairHits 2821455 23 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [23,22,69,68,207,11660,1495,252] [390] b77_r0x0x1x0x b77_r0x0x1x1x
private theorem b77_r0x0x : hits 2821455 1 [(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935,23,22,69,68,207,11660,1495,252,390] := pairHits 2821455 1 23 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935] [23,22,69,68,207,11660,1495,252,390] b77_r0x0x0x b77_r0x0x1x
private theorem b77_r0x1x0x0x : hits 2821455 41 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [41,40,368,6929,204,615,286,1352] := by decide +kernel
private theorem b77_r0x1x0x1x : hits 2821455 697 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r0x1x0x : hits 2821455 41 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [41,40,368,6929,204,615,286,1352] := pairHits 2821455 41 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [41,40,368,6929,204,615,286,1352] [] b77_r0x1x0x0x b77_r0x1x0x1x
private theorem b77_r0x1x1x0x : hits 2821455 943 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r0x1x1x1x : hits 2821455 16031 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r0x1x1x : hits 2821455 943 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := pairHits 2821455 943 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [] [] b77_r0x1x1x0x b77_r0x1x1x1x
private theorem b77_r0x1x : hits 2821455 41 [(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [41,40,368,6929,204,615,286,1352] := pairHits 2821455 41 23 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [41,40,368,6929,204,615,286,1352] [] b77_r0x1x0x b77_r0x1x1x
private theorem b77_r0x : hits 2821455 1 [(41,1),(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935,23,22,69,68,207,11660,1495,252,390,41,40,368,6929,204,615,286,1352] := pairHits 2821455 1 41 [(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935,23,22,69,68,207,11660,1495,252,390] [41,40,368,6929,204,615,286,1352] b77_r0x0x b77_r0x1x
private theorem b77_r1x0x0x0x : hits 2821455 53 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [52,476,689,264,3444,4080] := by decide +kernel
private theorem b77_r1x0x0x1x : hits 2821455 901 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [901,2703] := by decide +kernel
private theorem b77_r1x0x0x : hits 2821455 53 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [52,476,689,264,3444,4080,901,2703] := pairHits 2821455 53 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [52,476,689,264,3444,4080] [901,2703] b77_r1x0x0x0x b77_r1x0x0x1x
private theorem b77_r1x0x1x0x : hits 2821455 1219 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r1x0x1x1x : hits 2821455 20723 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r1x0x1x : hits 2821455 1219 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := pairHits 2821455 1219 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [] [] b77_r1x0x1x0x b77_r1x0x1x1x
private theorem b77_r1x0x : hits 2821455 53 [(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [52,476,689,264,3444,4080,901,2703] := pairHits 2821455 53 23 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [52,476,689,264,3444,4080,901,2703] [] b77_r1x0x0x b77_r1x0x1x
private theorem b77_r1x1x0x0x : hits 2821455 2173 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [15210] := by decide +kernel
private theorem b77_r1x1x0x1x : hits 2821455 36941 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r1x1x0x : hits 2821455 2173 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [15210] := pairHits 2821455 2173 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [15210] [] b77_r1x1x0x0x b77_r1x1x0x1x
private theorem b77_r1x1x1x0x : hits 2821455 49979 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r1x1x1x1x : hits 2821455 849643 [(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := by decide +kernel
private theorem b77_r1x1x1x : hits 2821455 49979 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [] := pairHits 2821455 49979 17 [(11,1),(7,1),(5,1),(13,2),(3,2)] [] [] b77_r1x1x1x0x b77_r1x1x1x1x
private theorem b77_r1x1x : hits 2821455 2173 [(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [15210] := pairHits 2821455 2173 23 [(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [15210] [] b77_r1x1x0x b77_r1x1x1x
private theorem b77_r1x : hits 2821455 53 [(41,1),(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [52,476,689,264,3444,4080,901,2703,15210] := pairHits 2821455 53 41 [(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [52,476,689,264,3444,4080,901,2703] [15210] b77_r1x0x b77_r1x1x
private theorem b77_r : hits 2821455 1 [(53,1),(41,1),(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] = [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935,23,22,69,68,207,11660,1495,252,390,41,40,368,6929,204,615,286,1352,52,476,689,264,3444,4080,901,2703,15210] := pairHits 2821455 1 53 [(41,1),(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)] [3,2,9,8,13,12,39,169,168,506,5,4,15,14,45,44,65,7,6,21,20,91,90,272,819,35,34,105,104,11,10,33,143,1287,5576,55,164,714,77,230,9009,17,16,51,153,220,84,1104,119,560,935,23,22,69,68,207,11660,1495,252,390,41,40,368,6929,204,615,286,1352] [52,476,689,264,3444,4080,901,2703,15210] b77_r0x b77_r1x
private theorem found77 : ∃ m, A225399 m = 77 := by
  apply certify 77 2821455 4 [(53,1),(41,1),(23,1),(17,1),(11,1),(7,1),(5,1),(13,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime53,prime41,prime23,prime17,prime11,prime7,prime5,prime13,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b77_r (by decide +kernel)

private theorem b78_r0x0x0x : hits 2491775 1 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135] := by decide +kernel
private theorem b78_r0x0x1x : hits 2491775 17 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [17,16,51,50,153,84,2295,119,594,5355,560,935,220] := by decide +kernel
private theorem b78_r0x0x : hits 2491775 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135,17,16,51,50,153,84,2295,119,594,5355,560,935,220] := pairHits 2491775 1 17 [(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135] [17,16,51,50,153,84,2295,119,594,5355,560,935,220] b78_r0x0x0x b78_r0x0x1x
private theorem b78_r0x1x0x : hits 2491775 41 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [41,40,205,204,615,287,286,450,1599] := by decide +kernel
private theorem b78_r0x1x1x : hits 2491775 697 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b78_r0x1x : hits 2491775 41 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [41,40,205,204,615,287,286,450,1599] := pairHits 2491775 41 17 [(13,1),(11,1),(7,1),(5,2),(3,3)] [41,40,205,204,615,287,286,450,1599] [] b78_r0x1x0x b78_r0x1x1x
private theorem b78_r0x : hits 2491775 1 [(41,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135,17,16,51,50,153,84,2295,119,594,5355,560,935,220,41,40,205,204,615,287,286,450,1599] := pairHits 2491775 1 41 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135,17,16,51,50,153,84,2295,119,594,5355,560,935,220] [41,40,205,204,615,287,286,450,1599] b78_r0x0x b78_r0x1x
private theorem b78_r1x0x0x : hits 2491775 103 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [103,102,308,2574,720,3399] := by decide +kernel
private theorem b78_r1x0x1x : hits 2491775 1751 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b78_r1x0x : hits 2491775 103 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [103,102,308,2574,720,3399] := pairHits 2491775 103 17 [(13,1),(11,1),(7,1),(5,2),(3,3)] [103,102,308,2574,720,3399] [] b78_r1x0x0x b78_r1x0x1x
private theorem b78_r1x1x0x : hits 2491775 4223 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [4223] := by decide +kernel
private theorem b78_r1x1x1x : hits 2491775 71791 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b78_r1x1x : hits 2491775 4223 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [4223] := pairHits 2491775 4223 17 [(13,1),(11,1),(7,1),(5,2),(3,3)] [4223] [] b78_r1x1x0x b78_r1x1x1x
private theorem b78_r1x : hits 2491775 103 [(41,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [103,102,308,2574,720,3399,4223] := pairHits 2491775 103 41 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [103,102,308,2574,720,3399] [4223] b78_r1x0x b78_r1x1x
private theorem b78_r : hits 2491775 1 [(103,1),(41,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135,17,16,51,50,153,84,2295,119,594,5355,560,935,220,41,40,205,204,615,287,286,450,1599,103,102,308,2574,720,3399,4223] := pairHits 2491775 1 103 [(41,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,25,24,224,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,164,824,77,2079,384,13,12,39,351,350,65,64,90,272,819,143,714,135135,17,16,51,50,153,84,2295,119,594,5355,560,935,220,41,40,205,204,615,287,286,450,1599] [103,102,308,2574,720,3399,4223] b78_r0x b78_r1x
private theorem found78 : ∃ m, A225399 m = 78 := by
  apply certify 78 2491775 7 [(103,1),(41,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime103,prime41,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b78_r (by decide +kernel)

private theorem b79_r0x0x0x0x : hits 1240842239 1 [(5,1),(31,2),(7,2),(3,4)] = [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154] := by decide +kernel
private theorem b79_r0x0x0x1x : hits 1240842239 11 [(5,1),(31,2),(7,2),(3,4)] = [11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934] := by decide +kernel
private theorem b79_r0x0x0x : hits 1240842239 1 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934] := pairHits 1240842239 1 11 [(5,1),(31,2),(7,2),(3,4)] [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154] [11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934] b79_r0x0x0x0x b79_r0x0x0x1x
private theorem b79_r0x0x1x0x : hits 1240842239 13 [(5,1),(31,2),(7,2),(3,4)] = [13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015] := by decide +kernel
private theorem b79_r0x0x1x1x : hits 1240842239 143 [(5,1),(31,2),(7,2),(3,4)] = [143,81080,714] := by decide +kernel
private theorem b79_r0x0x1x : hits 1240842239 13 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714] := pairHits 1240842239 13 11 [(5,1),(31,2),(7,2),(3,4)] [13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015] [143,81080,714] b79_r0x0x1x0x b79_r0x0x1x1x
private theorem b79_r0x0x : hits 1240842239 1 [(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934,13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714] := pairHits 1240842239 1 13 [(11,1),(5,1),(31,2),(7,2),(3,4)] [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934] [13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714] b79_r0x0x0x b79_r0x0x1x
private theorem b79_r0x1x0x0x : hits 1240842239 17 [(5,1),(31,2),(7,2),(3,4)] = [17,16,51,153,119,832,527,84,255,594] := by decide +kernel
private theorem b79_r0x1x0x1x : hits 1240842239 187 [(5,1),(31,2),(7,2),(3,4)] = [186,560,935] := by decide +kernel
private theorem b79_r0x1x0x : hits 1240842239 17 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [17,16,51,153,119,832,527,84,255,594,186,560,935] := pairHits 1240842239 17 11 [(5,1),(31,2),(7,2),(3,4)] [17,16,51,153,119,832,527,84,255,594] [186,560,935] b79_r0x1x0x0x b79_r0x1x0x1x
private theorem b79_r0x1x1x0x : hits 1240842239 221 [(5,1),(31,2),(7,2),(3,4)] = [220] := by decide +kernel
private theorem b79_r0x1x1x1x : hits 1240842239 2431 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r0x1x1x : hits 1240842239 221 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [220] := pairHits 1240842239 221 11 [(5,1),(31,2),(7,2),(3,4)] [220] [] b79_r0x1x1x0x b79_r0x1x1x1x
private theorem b79_r0x1x : hits 1240842239 17 [(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [17,16,51,153,119,832,527,84,255,594,186,560,935,220] := pairHits 1240842239 17 13 [(11,1),(5,1),(31,2),(7,2),(3,4)] [17,16,51,153,119,832,527,84,255,594,186,560,935] [220] b79_r0x1x0x b79_r0x1x1x
private theorem b79_r0x : hits 1240842239 1 [(17,1),(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934,13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714,17,16,51,153,119,832,527,84,255,594,186,560,935,220] := pairHits 1240842239 1 17 [(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934,13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714] [17,16,51,153,119,832,527,84,255,594,186,560,935,220] b79_r0x0x b79_r0x1x
private theorem b79_r1x0x0x0x : hits 1240842239 2027 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x0x0x1x : hits 1240842239 22297 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x0x0x : hits 1240842239 2027 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 2027 11 [(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x0x0x0x b79_r1x0x0x1x
private theorem b79_r1x0x1x0x : hits 1240842239 26351 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x0x1x1x : hits 1240842239 289861 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x0x1x : hits 1240842239 26351 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 26351 11 [(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x0x1x0x b79_r1x0x1x1x
private theorem b79_r1x0x : hits 1240842239 2027 [(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 2027 13 [(11,1),(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x0x0x b79_r1x0x1x
private theorem b79_r1x1x0x0x : hits 1240842239 34459 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x1x0x1x : hits 1240842239 379049 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x1x0x : hits 1240842239 34459 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 34459 11 [(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x1x0x0x b79_r1x1x0x1x
private theorem b79_r1x1x1x0x : hits 1240842239 447967 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x1x1x1x : hits 1240842239 4927637 [(5,1),(31,2),(7,2),(3,4)] = [] := by decide +kernel
private theorem b79_r1x1x1x : hits 1240842239 447967 [(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 447967 11 [(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x1x1x0x b79_r1x1x1x1x
private theorem b79_r1x1x : hits 1240842239 34459 [(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 34459 13 [(11,1),(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x1x0x b79_r1x1x1x
private theorem b79_r1x : hits 1240842239 2027 [(17,1),(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [] := pairHits 1240842239 2027 17 [(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] [] [] b79_r1x0x b79_r1x1x
private theorem b79_r : hits 1240842239 1 [(2027,1),(17,1),(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] = [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934,13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714,17,16,51,153,119,832,527,84,255,594,186,560,935,220] := pairHits 1240842239 1 2027 [(17,1),(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)] [3,2,9,8,27,26,80,7,6,21,20,63,62,48,441,440,3968,31,30,279,216,960,5,4,15,14,44,135,35,34,104,155,154,11,10,33,32,98,77,2079,539,340,1023,55,54,495,384,11934,13,12,39,351,1053,90,272,10880,65,64,195,1364,4095,2015,143,81080,714,17,16,51,153,119,832,527,84,255,594,186,560,935,220] [] b79_r0x b79_r1x
private theorem found79 : ∃ m, A225399 m = 79 := by
  apply certify 79 1240842239 14 [(2027,1),(17,1),(13,1),(11,1),(5,1),(31,2),(7,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime2027,prime17,prime13,prime11,prime5,prime31,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b79_r (by decide +kernel)

private theorem b80_r0x0x0x : hits 20127744 1 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095] := by decide +kernel
private theorem b80_r0x0x1x : hits 20127744 17 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [17,16,51,153,152,560,84,255,935,119,594,5355,220,2431] := by decide +kernel
private theorem b80_r0x0x : hits 20127744 1 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095,17,16,51,153,152,560,84,255,935,119,594,5355,220,2431] := pairHits 20127744 1 17 [(13,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095] [17,16,51,153,152,560,84,255,935,119,594,5355,220,2431] b80_r0x0x0x b80_r0x0x1x
private theorem b80_r0x1x0x : hits 20127744 19 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [19,18,56,170,512,209,208,95,285,132,5984,1235,1728] := by decide +kernel
private theorem b80_r0x1x1x : hits 20127744 323 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [968] := by decide +kernel
private theorem b80_r0x1x : hits 20127744 19 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [19,18,56,170,512,209,208,95,285,132,5984,1235,1728,968] := pairHits 20127744 19 17 [(13,1),(7,1),(5,1),(11,2),(3,3)] [19,18,56,170,512,209,208,95,285,132,5984,1235,1728] [968] b80_r0x1x0x b80_r0x1x1x
private theorem b80_r0x : hits 20127744 1 [(19,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095,17,16,51,153,152,560,84,255,935,119,594,5355,220,2431,19,18,56,170,512,209,208,95,285,132,5984,1235,1728,968] := pairHits 20127744 1 19 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095,17,16,51,153,152,560,84,255,935,119,594,5355,220,2431] [19,18,56,170,512,209,208,95,285,132,5984,1235,1728,968] b80_r0x0x b80_r0x1x
private theorem b80_r1x0x0x : hits 20127744 103 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [103,102,308,720] := by decide +kernel
private theorem b80_r1x0x1x : hits 20127744 1751 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [] := by decide +kernel
private theorem b80_r1x0x : hits 20127744 103 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [103,102,308,720] := pairHits 20127744 103 17 [(13,1),(7,1),(5,1),(11,2),(3,3)] [103,102,308,720] [] b80_r1x0x0x b80_r1x0x1x
private theorem b80_r1x1x0x : hits 20127744 1957 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [] := by decide +kernel
private theorem b80_r1x1x1x : hits 20127744 33269 [(13,1),(7,1),(5,1),(11,2),(3,3)] = [] := by decide +kernel
private theorem b80_r1x1x : hits 20127744 1957 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [] := pairHits 20127744 1957 17 [(13,1),(7,1),(5,1),(11,2),(3,3)] [] [] b80_r1x1x0x b80_r1x1x1x
private theorem b80_r1x : hits 20127744 103 [(19,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [103,102,308,720] := pairHits 20127744 103 19 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] [103,102,308,720] [] b80_r1x0x b80_r1x1x
private theorem b80_r : hits 20127744 1 [(103,1),(19,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] = [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095,17,16,51,153,152,560,84,255,935,119,594,5355,220,2431,19,18,56,170,512,209,208,95,285,132,5984,1235,1728,968,103,102,308,720] := pairHits 20127744 1 103 [(19,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)] [3,2,9,8,27,26,11,10,33,32,120,363,1088,5,4,15,14,44,135,55,54,494,7,6,21,20,63,189,77,76,2079,35,34,104,384,13,12,39,38,351,143,65,64,714,90,272,455,4095,17,16,51,153,152,560,84,255,935,119,594,5355,220,2431,19,18,56,170,512,209,208,95,285,132,5984,1235,1728,968] [103,102,308,720] b80_r0x b80_r1x
private theorem found80 : ∃ m, A225399 m = 80 := by
  apply certify 80 20127744 13 [(103,1),(19,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime103,prime19,prime17,prime13,prime7,prime5,prime11,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b80_r (by decide +kernel)

private theorem b81_r0x0x0x0x : hits 750002175 1 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714] := by decide +kernel
private theorem b81_r0x0x0x1x : hits 750002175 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [17,16,51,50,153,84,255,1275,119,560,935,220,4640] := by decide +kernel
private theorem b81_r0x0x0x : hits 750002175 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640] := pairHits 750002175 1 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714] [17,16,51,50,153,84,255,1275,119,560,935,220,4640] b81_r0x0x0x0x b81_r0x0x0x1x
private theorem b81_r0x0x1x0x : hits 750002175 29 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [29,28,87,260,144,2175,203,319,2870,2639] := by decide +kernel
private theorem b81_r0x0x1x1x : hits 750002175 493 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [492,2464] := by decide +kernel
private theorem b81_r0x0x1x : hits 750002175 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [29,28,87,260,144,2175,203,319,2870,2639,492,2464] := pairHits 750002175 29 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [29,28,87,260,144,2175,203,319,2870,2639] [492,2464] b81_r0x0x1x0x b81_r0x0x1x1x
private theorem b81_r0x0x : hits 750002175 1 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640,29,28,87,260,144,2175,203,319,2870,2639,492,2464] := pairHits 750002175 1 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640] [29,28,87,260,144,2175,203,319,2870,2639,492,2464] b81_r0x0x0x b81_r0x0x1x
private theorem b81_r0x1x0x0x : hits 750002175 41 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [41,40,204,615,1024,287,286,450,4059,1599] := by decide +kernel
private theorem b81_r0x1x0x1x : hits 750002175 697 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [696] := by decide +kernel
private theorem b81_r0x1x0x : hits 750002175 41 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [41,40,204,615,1024,287,286,450,4059,1599,696] := pairHits 750002175 41 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [41,40,204,615,1024,287,286,450,4059,1599] [696] b81_r0x1x0x0x b81_r0x1x0x1x
private theorem b81_r0x1x1x0x : hits 750002175 1189 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [1189] := by decide +kernel
private theorem b81_r0x1x1x1x : hits 750002175 20213 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r0x1x1x : hits 750002175 1189 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [1189] := pairHits 750002175 1189 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [1189] [] b81_r0x1x1x0x b81_r0x1x1x1x
private theorem b81_r0x1x : hits 750002175 41 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [41,40,204,615,1024,287,286,450,4059,1599,696,1189] := pairHits 750002175 41 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [41,40,204,615,1024,287,286,450,4059,1599,696] [1189] b81_r0x1x0x b81_r0x1x1x
private theorem b81_r0x : hits 750002175 1 [(41,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640,29,28,87,260,144,2175,203,319,2870,2639,492,2464,41,40,204,615,1024,287,286,450,4059,1599,696,1189] := pairHits 750002175 1 41 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640,29,28,87,260,144,2175,203,319,2870,2639,492,2464] [41,40,204,615,1024,287,286,450,4059,1599,696,1189] b81_r0x0x b81_r0x1x
private theorem b81_r1x0x0x0x : hits 750002175 15083 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x0x0x1x : hits 750002175 256411 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x0x0x : hits 750002175 15083 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 15083 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x0x0x0x b81_r1x0x0x1x
private theorem b81_r1x0x1x0x : hits 750002175 437407 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x0x1x1x : hits 750002175 7435919 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x0x1x : hits 750002175 437407 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 437407 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x0x1x0x b81_r1x0x1x1x
private theorem b81_r1x0x : hits 750002175 15083 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 15083 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x0x0x b81_r1x0x1x
private theorem b81_r1x1x0x0x : hits 750002175 618403 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x1x0x1x : hits 750002175 10512851 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x1x0x : hits 750002175 618403 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 618403 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x1x0x0x b81_r1x1x0x1x
private theorem b81_r1x1x1x0x : hits 750002175 17933687 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x1x1x1x : hits 750002175 304872679 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b81_r1x1x1x : hits 750002175 17933687 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 17933687 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x1x1x0x b81_r1x1x1x1x
private theorem b81_r1x1x : hits 750002175 618403 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 618403 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x1x0x b81_r1x1x1x
private theorem b81_r1x : hits 750002175 15083 [(41,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 750002175 15083 41 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b81_r1x0x b81_r1x1x
private theorem b81_r : hits 750002175 1 [(15083,1),(41,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640,29,28,87,260,144,2175,203,319,2870,2639,492,2464,41,40,204,615,1024,287,286,450,4059,1599,696,1189] := pairHits 750002175 1 15083 [(41,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,164,77,231,384,13,12,39,116,65,64,90,272,819,4095,143,714,17,16,51,50,153,84,255,1275,119,560,935,220,4640,29,28,87,260,144,2175,203,319,2870,2639,492,2464,41,40,204,615,1024,287,286,450,4059,1599,696,1189] [] b81_r0x b81_r1x
private theorem found81 : ∃ m, A225399 m = 81 := by
  apply certify 81 750002175 13 [(15083,1),(41,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime15083,prime41,prime29,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b81_r (by decide +kernel)

private theorem b82_r0x0x0x0x : hits 10078548480 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431] := by decide +kernel
private theorem b82_r0x0x0x1x : hits 10078548480 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [19,18,56,170,95,285,132,1196,5984,209,208,322] := by decide +kernel
private theorem b82_r0x0x0x : hits 10078548480 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322] := pairHits 10078548480 1 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431] [19,18,56,170,95,285,132,1196,5984,209,208,322] b82_r0x0x0x0x b82_r0x0x0x1x
private theorem b82_r0x0x1x0x : hits 10078548480 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736] := by decide +kernel
private theorem b82_r0x0x1x1x : hits 10078548480 437 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [2184,3059] := by decide +kernel
private theorem b82_r0x0x1x : hits 10078548480 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] := pairHits 10078548480 23 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736] [2184,3059] b82_r0x0x1x0x b82_r0x0x1x1x
private theorem b82_r0x0x : hits 10078548480 1 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] := pairHits 10078548480 1 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322] [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] b82_r0x0x0x b82_r0x0x1x
private theorem b82_r0x1x0x0x : hits 10078548480 9829 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r0x1x0x1x : hits 10078548480 186751 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r0x1x0x : hits 10078548480 9829 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 9829 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r0x1x0x0x b82_r0x1x0x1x
private theorem b82_r0x1x1x0x : hits 10078548480 226067 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r0x1x1x1x : hits 10078548480 4295273 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r0x1x1x : hits 10078548480 226067 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 226067 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r0x1x1x0x b82_r0x1x1x1x
private theorem b82_r0x1x : hits 10078548480 9829 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 9829 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r0x1x0x b82_r0x1x1x
private theorem b82_r0x : hits 10078548480 1 [(9829,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] := pairHits 10078548480 1 9829 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] [] b82_r0x0x b82_r0x1x
private theorem b82_r1x0x0x0x : hits 10078548480 60317 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x0x0x1x : hits 10078548480 1146023 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x0x0x : hits 10078548480 60317 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 60317 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x0x0x0x b82_r1x0x0x1x
private theorem b82_r1x0x1x0x : hits 10078548480 1387291 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x0x1x1x : hits 10078548480 26358529 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x0x1x : hits 10078548480 1387291 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 1387291 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x0x1x0x b82_r1x0x1x1x
private theorem b82_r1x0x : hits 10078548480 60317 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 60317 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x0x0x b82_r1x0x1x
private theorem b82_r1x1x0x0x : hits 10078548480 592855793 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x1x0x1x : hits 10078548480 11264260067 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x1x0x : hits 10078548480 592855793 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 592855793 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x1x0x0x b82_r1x1x0x1x
private theorem b82_r1x1x1x0x : hits 10078548480 13635683239 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x1x1x1x : hits 10078548480 259077981541 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b82_r1x1x1x : hits 10078548480 13635683239 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 13635683239 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x1x1x0x b82_r1x1x1x1x
private theorem b82_r1x1x : hits 10078548480 592855793 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 592855793 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x1x0x b82_r1x1x1x
private theorem b82_r1x : hits 10078548480 60317 [(9829,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 10078548480 60317 9829 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b82_r1x0x b82_r1x1x
private theorem b82_r : hits 10078548480 1 [(60317,1),(9829,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] := pairHits 10078548480 1 60317 [(9829,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,1287,714,17,16,51,153,152,84,255,119,560,935,220,1104,2431,19,18,56,170,95,285,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,2184,3059] [] b82_r0x b82_r1x
private theorem found82 : ∃ m, A225399 m = 82 := by
  apply certify 82 10078548480 9 [(60317,1),(9829,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime60317,prime9829,prime23,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b82_r (by decide +kernel)

private theorem b83_r0x0x0x : hits 39916799 1 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024] := by decide +kernel
private theorem b83_r0x0x1x : hits 39916799 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [17,16,51,50,153,459,84,255,119,594,560,935,220,1104] := by decide +kernel
private theorem b83_r0x0x : hits 39916799 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024,17,16,51,50,153,459,84,255,119,594,560,935,220,1104] := pairHits 39916799 1 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024] [17,16,51,50,153,459,84,255,119,594,560,935,220,1104] b83_r0x0x0x b83_r0x0x1x
private theorem b83_r0x1x0x : hits 39916799 23 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [23,22,69,68,207,575,161,160,252,299,896,1495] := by decide +kernel
private theorem b83_r0x1x1x : hits 39916799 391 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [390,3519] := by decide +kernel
private theorem b83_r0x1x : hits 39916799 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [23,22,69,68,207,575,161,160,252,299,896,1495,390,3519] := pairHits 39916799 23 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [23,22,69,68,207,575,161,160,252,299,896,1495] [390,3519] b83_r0x1x0x b83_r0x1x1x
private theorem b83_r0x : hits 39916799 1 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024,17,16,51,50,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,575,161,160,252,299,896,1495,390,3519] := pairHits 39916799 1 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024,17,16,51,50,153,459,84,255,119,594,560,935,220,1104] [23,22,69,68,207,575,161,160,252,299,896,1495,390,3519] b83_r0x0x b83_r0x1x
private theorem b83_r1x0x0x : hits 39916799 7853 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [7853] := by decide +kernel
private theorem b83_r1x0x1x : hits 39916799 133501 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b83_r1x0x : hits 39916799 7853 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [7853] := pairHits 39916799 7853 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [7853] [] b83_r1x0x0x b83_r1x0x1x
private theorem b83_r1x1x0x : hits 39916799 180619 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b83_r1x1x1x : hits 39916799 3070523 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b83_r1x1x : hits 39916799 180619 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 39916799 180619 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b83_r1x1x0x b83_r1x1x1x
private theorem b83_r1x : hits 39916799 7853 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [7853] := pairHits 39916799 7853 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [7853] [] b83_r1x0x b83_r1x1x
private theorem b83_r : hits 39916799 1 [(7853,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024,17,16,51,50,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,575,161,160,252,299,896,1495,390,3519,7853] := pairHits 39916799 1 7853 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,135,25,24,224,2024,7,6,21,20,63,35,34,104,175,11,10,33,32,99,55,54,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,272,143,1287,714,25024,17,16,51,50,153,459,84,255,119,594,560,935,220,1104,23,22,69,68,207,575,161,160,252,299,896,1495,390,3519] [7853] b83_r0x b83_r1x
private theorem found83 : ∃ m, A225399 m = 83 := by
  apply certify 83 39916799 8 [(7853,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime7853,prime23,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b83_r (by decide +kernel)

private theorem b84_r0x0x0x0x : hits 34459424 1 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714] := by decide +kernel
private theorem b84_r0x0x0x1x : hits 34459424 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640] := by decide +kernel
private theorem b84_r0x0x0x : hits 34459424 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640] := pairHits 34459424 1 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714] [17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640] b84_r0x0x0x0x b84_r0x0x0x1x
private theorem b84_r0x0x1x0x : hits 34459424 29 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [29,28,87,260,144,203,377,2639] := by decide +kernel
private theorem b84_r0x0x1x1x : hits 34459424 493 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [2464] := by decide +kernel
private theorem b84_r0x0x1x : hits 34459424 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [29,28,87,260,144,203,377,2639,2464] := pairHits 34459424 29 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [29,28,87,260,144,203,377,2639] [2464] b84_r0x0x1x0x b84_r0x0x1x1x
private theorem b84_r0x0x : hits 34459424 1 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640,29,28,87,260,144,203,377,2639,2464] := pairHits 34459424 1 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640] [29,28,87,260,144,203,377,2639,2464] b84_r0x0x0x b84_r0x0x1x
private theorem b84_r0x1x0x0x : hits 34459424 71 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [71,70,638,780,58575,923] := by decide +kernel
private theorem b84_r0x1x0x1x : hits 34459424 1207 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [15690] := by decide +kernel
private theorem b84_r0x1x0x : hits 34459424 71 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [71,70,638,780,58575,923,15690] := pairHits 34459424 71 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [71,70,638,780,58575,923] [15690] b84_r0x1x0x0x b84_r0x1x0x1x
private theorem b84_r0x1x1x0x : hits 34459424 2059 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [10295] := by decide +kernel
private theorem b84_r0x1x1x1x : hits 34459424 35003 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r0x1x1x : hits 34459424 2059 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [10295] := pairHits 34459424 2059 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [10295] [] b84_r0x1x1x0x b84_r0x1x1x1x
private theorem b84_r0x1x : hits 34459424 71 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [71,70,638,780,58575,923,15690,10295] := pairHits 34459424 71 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [71,70,638,780,58575,923,15690] [10295] b84_r0x1x0x b84_r0x1x1x
private theorem b84_r0x : hits 34459424 1 [(71,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640,29,28,87,260,144,203,377,2639,2464,71,70,638,780,58575,923,15690,10295] := pairHits 34459424 1 71 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640,29,28,87,260,144,203,377,2639,2464] [71,70,638,780,58575,923,15690,10295] b84_r0x0x b84_r0x1x
private theorem b84_r1x0x0x0x : hits 34459424 523 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [522,6799] := by decide +kernel
private theorem b84_r1x0x0x1x : hits 34459424 8891 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x0x0x : hits 34459424 523 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [522,6799] := pairHits 34459424 523 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [522,6799] [] b84_r1x0x0x0x b84_r1x0x0x1x
private theorem b84_r1x0x1x0x : hits 34459424 15167 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x0x1x1x : hits 34459424 257839 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x0x1x : hits 34459424 15167 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 34459424 15167 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b84_r1x0x1x0x b84_r1x0x1x1x
private theorem b84_r1x0x : hits 34459424 523 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [522,6799] := pairHits 34459424 523 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [522,6799] [] b84_r1x0x0x b84_r1x0x1x
private theorem b84_r1x1x0x0x : hits 34459424 37133 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x1x0x1x : hits 34459424 631261 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x1x0x : hits 34459424 37133 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 34459424 37133 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b84_r1x1x0x0x b84_r1x1x0x1x
private theorem b84_r1x1x1x0x : hits 34459424 1076857 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x1x1x1x : hits 34459424 18306569 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b84_r1x1x1x : hits 34459424 1076857 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 34459424 1076857 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b84_r1x1x1x0x b84_r1x1x1x1x
private theorem b84_r1x1x : hits 34459424 37133 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 34459424 37133 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b84_r1x1x0x b84_r1x1x1x
private theorem b84_r1x : hits 34459424 523 [(71,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [522,6799] := pairHits 34459424 523 71 [(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [522,6799] [] b84_r1x0x b84_r1x1x
private theorem b84_r : hits 34459424 1 [(523,1),(71,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640,29,28,87,260,144,203,377,2639,2464,71,70,638,780,58575,923,15690,10295,522,6799] := pairHits 34459424 1 523 [(71,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,405,25,24,224,7,6,21,20,567,35,34,104,175,174,11,10,33,32,99,55,54,77,231,2079,13,12,39,116,351,350,65,324,90,272,143,142,714,17,16,51,50,153,84,425,1275,119,594,560,935,220,1988,4640,29,28,87,260,144,203,377,2639,2464,71,70,638,780,58575,923,15690,10295] [522,6799] b84_r0x b84_r1x
private theorem found84 : ∃ m, A225399 m = 84 := by
  apply certify 84 34459424 5 [(523,1),(71,1),(29,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime523,prime71,prime29,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b84_r (by decide +kernel)

private theorem b85_r0x0x0x0x : hits 27744255 1 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780] := by decide +kernel
private theorem b85_r0x0x0x1x : hits 27744255 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,512,95,132,5984,209,627,322,11304] := by decide +kernel
private theorem b85_r0x0x0x : hits 27744255 1 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304] := pairHits 27744255 1 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780] [19,18,56,170,512,95,132,5984,209,627,322,11304] b85_r0x0x0x0x b85_r0x0x0x1x
private theorem b85_r0x0x1x0x : hits 27744255 23 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [23,22,69,68,620,114,160,252,759,3519,2736,21504] := by decide +kernel
private theorem b85_r0x0x1x1x : hits 27744255 437 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [3059] := by decide +kernel
private theorem b85_r0x0x1x : hits 27744255 23 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [23,22,69,68,620,114,160,252,759,3519,2736,21504,3059] := pairHits 27744255 23 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [23,22,69,68,620,114,160,252,759,3519,2736,21504] [3059] b85_r0x0x1x0x b85_r0x0x1x1x
private theorem b85_r0x0x : hits 27744255 1 [(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304,23,22,69,68,620,114,160,252,759,3519,2736,21504,3059] := pairHits 27744255 1 23 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304] [23,22,69,68,620,114,160,252,759,3519,2736,21504,3059] b85_r0x0x0x b85_r0x0x1x
private theorem b85_r0x1x0x0x : hits 27744255 31 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [31,30,92,279,836,154,216,341,340,1023,527,5796] := by decide +kernel
private theorem b85_r0x1x0x1x : hits 27744255 589 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [2944] := by decide +kernel
private theorem b85_r0x1x0x : hits 27744255 31 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [31,30,92,279,836,154,216,341,340,1023,527,5796,2944] := pairHits 27744255 31 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [31,30,92,279,836,154,216,341,340,1023,527,5796] [2944] b85_r0x1x0x0x b85_r0x1x0x1x
private theorem b85_r0x1x1x0x : hits 27744255 713 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [713] := by decide +kernel
private theorem b85_r0x1x1x1x : hits 27744255 13547 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r0x1x1x : hits 27744255 713 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [713] := pairHits 27744255 713 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [713] [] b85_r0x1x1x0x b85_r0x1x1x1x
private theorem b85_r0x1x : hits 27744255 31 [(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [31,30,92,279,836,154,216,341,340,1023,527,5796,2944,713] := pairHits 27744255 31 23 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [31,30,92,279,836,154,216,341,340,1023,527,5796,2944] [713] b85_r0x1x0x b85_r0x1x1x
private theorem b85_r0x : hits 27744255 1 [(31,1),(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304,23,22,69,68,620,114,160,252,759,3519,2736,21504,3059,31,30,92,279,836,154,216,341,340,1023,527,5796,2944,713] := pairHits 27744255 1 31 [(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304,23,22,69,68,620,114,160,252,759,3519,2736,21504,3059] [31,30,92,279,836,154,216,341,340,1023,527,5796,2944,713] b85_r0x0x b85_r0x1x
private theorem b85_r1x0x0x0x : hits 27744255 157 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [2355,1727] := by decide +kernel
private theorem b85_r1x0x0x1x : hits 27744255 2983 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x0x0x : hits 27744255 157 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [2355,1727] := pairHits 27744255 157 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [2355,1727] [] b85_r1x0x0x0x b85_r1x0x0x1x
private theorem b85_r1x0x1x0x : hits 27744255 3611 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x0x1x1x : hits 27744255 68609 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x0x1x : hits 27744255 3611 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 27744255 3611 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [] [] b85_r1x0x1x0x b85_r1x0x1x1x
private theorem b85_r1x0x : hits 27744255 157 [(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [2355,1727] := pairHits 27744255 157 23 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [2355,1727] [] b85_r1x0x0x b85_r1x0x1x
private theorem b85_r1x1x0x0x : hits 27744255 4867 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x1x0x1x : hits 27744255 92473 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x1x0x : hits 27744255 4867 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 27744255 4867 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [] [] b85_r1x1x0x0x b85_r1x1x0x1x
private theorem b85_r1x1x1x0x : hits 27744255 111941 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x1x1x1x : hits 27744255 2126879 [(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b85_r1x1x1x : hits 27744255 111941 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 27744255 111941 19 [(17,1),(11,1),(7,1),(5,1),(3,3)] [] [] b85_r1x1x1x0x b85_r1x1x1x1x
private theorem b85_r1x1x : hits 27744255 4867 [(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 27744255 4867 23 [(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [] [] b85_r1x1x0x b85_r1x1x1x
private theorem b85_r1x : hits 27744255 157 [(31,1),(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [2355,1727] := pairHits 27744255 157 31 [(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [2355,1727] [] b85_r1x0x b85_r1x1x
private theorem b85_r : hits 27744255 1 [(157,1),(31,1),(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304,23,22,69,68,620,114,160,252,759,3519,2736,21504,3059,31,30,92,279,836,154,216,341,340,1023,527,5796,2944,713,2355,1727] := pairHits 27744255 1 157 [(31,1),(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,5,4,15,14,45,44,135,7,6,21,20,63,62,189,35,34,314,11,10,33,32,55,54,495,76,230,384,17,16,153,152,459,84,255,119,594,186,560,11780,19,18,56,170,512,95,132,5984,209,627,322,11304,23,22,69,68,620,114,160,252,759,3519,2736,21504,3059,31,30,92,279,836,154,216,341,340,1023,527,5796,2944,713] [2355,1727] b85_r0x b85_r1x
private theorem found85 : ∃ m, A225399 m = 85 := by
  apply certify 85 27744255 11 [(157,1),(31,1),(23,1),(19,1),(17,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime157,prime31,prime23,prime19,prime17,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b85_r (by decide +kernel)

private theorem b86_r0x0x0x : hits 2203200 1 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714] := by decide +kernel
private theorem b86_r0x0x1x : hits 2203200 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988] := by decide +kernel
private theorem b86_r0x0x : hits 2203200 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714,17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988] := pairHits 2203200 1 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714] [17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988] b86_r0x0x0x b86_r0x0x1x
private theorem b86_r0x1x0x : hits 2203200 31 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [31,30,279,155,154,216,650,340,1704,11934,2015] := by decide +kernel
private theorem b86_r0x1x1x : hits 2203200 527 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [527] := by decide +kernel
private theorem b86_r0x1x : hits 2203200 31 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [31,30,279,155,154,216,650,340,1704,11934,2015,527] := pairHits 2203200 31 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [31,30,279,155,154,216,650,340,1704,11934,2015] [527] b86_r0x1x0x b86_r0x1x1x
private theorem b86_r0x : hits 2203200 1 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714,17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988,31,30,279,155,154,216,650,340,1704,11934,2015,527] := pairHits 2203200 1 31 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714,17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988] [31,30,279,155,154,216,650,340,1704,11934,2015,527] b86_r0x0x b86_r0x1x
private theorem b86_r1x0x0x : hits 2203200 71 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [71,70,496,780,3905,923] := by decide +kernel
private theorem b86_r1x0x1x : hits 2203200 1207 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b86_r1x0x : hits 2203200 71 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [71,70,496,780,3905,923] := pairHits 2203200 71 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [71,70,496,780,3905,923] [] b86_r1x0x0x b86_r1x0x1x
private theorem b86_r1x1x0x : hits 2203200 2201 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [2200] := by decide +kernel
private theorem b86_r1x1x1x : hits 2203200 37417 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b86_r1x1x : hits 2203200 2201 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [2200] := pairHits 2203200 2201 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [2200] [] b86_r1x1x0x b86_r1x1x1x
private theorem b86_r1x : hits 2203200 71 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [71,70,496,780,3905,923,2200] := pairHits 2203200 71 31 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [71,70,496,780,3905,923] [2200] b86_r1x0x b86_r1x1x
private theorem b86_r : hits 2203200 1 [(71,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714,17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988,31,30,279,155,154,216,650,340,1704,11934,2015,527,71,70,496,780,3905,923,2200] := pairHits 2203200 1 71 [(31,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,224,7,6,21,20,63,62,567,35,34,104,175,11,10,33,32,99,55,54,495,77,2079,13,12,39,351,350,1053,65,64,324,90,272,1364,143,142,714,17,16,51,50,153,84,425,119,594,2975,186,560,935,220,1988,31,30,279,155,154,216,650,340,1704,11934,2015,527] [71,70,496,780,3905,923,2200] b86_r0x b86_r1x
private theorem found86 : ∃ m, A225399 m = 86 := by
  apply certify 86 2203200 6 [(71,1),(31,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime71,prime31,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b86_r (by decide +kernel)

private theorem b87_r0x0x0x0x0x : hits 29016063999 1 [(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384] := by decide +kernel
private theorem b87_r0x0x0x0x1x : hits 29016063999 13 [(11,1),(7,1),(5,3),(3,3)] = [13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000] := by decide +kernel
private theorem b87_r0x0x0x0x : hits 29016063999 1 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000] := pairHits 29016063999 1 13 [(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384] [13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000] b87_r0x0x0x0x0x b87_r0x0x0x0x1x
private theorem b87_r0x0x0x1x0x : hits 29016063999 23 [(11,1),(7,1),(5,3),(3,3)] = [23,22,69,207,115,575,160,1449,252] := by decide +kernel
private theorem b87_r0x0x0x1x1x : hits 29016063999 299 [(11,1),(7,1),(5,3),(3,3)] = [299,896,7475] := by decide +kernel
private theorem b87_r0x0x0x1x : hits 29016063999 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [23,22,69,207,115,575,160,1449,252,299,896,7475] := pairHits 29016063999 23 13 [(11,1),(7,1),(5,3),(3,3)] [23,22,69,207,115,575,160,1449,252] [299,896,7475] b87_r0x0x0x1x0x b87_r0x0x0x1x1x
private theorem b87_r0x0x0x : hits 29016063999 1 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475] := pairHits 29016063999 1 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000] [23,22,69,207,115,575,160,1449,252,299,896,7475] b87_r0x0x0x0x b87_r0x0x0x1x
private theorem b87_r0x0x1x0x0x : hits 29016063999 29 [(11,1),(7,1),(5,3),(3,3)] = [29,28,87,260,144,3915,319,4784] := by decide +kernel
private theorem b87_r0x0x1x0x1x : hits 29016063999 377 [(11,1),(7,1),(5,3),(3,3)] = [377,2639] := by decide +kernel
private theorem b87_r0x0x1x0x : hits 29016063999 29 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [29,28,87,260,144,3915,319,4784,377,2639] := pairHits 29016063999 29 13 [(11,1),(7,1),(5,3),(3,3)] [29,28,87,260,144,3915,319,4784] [377,2639] b87_r0x0x1x0x0x b87_r0x0x1x0x1x
private theorem b87_r0x0x1x1x0x : hits 29016063999 667 [(11,1),(7,1),(5,3),(3,3)] = [2001,2000] := by decide +kernel
private theorem b87_r0x0x1x1x1x : hits 29016063999 8671 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r0x0x1x1x : hits 29016063999 667 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [2001,2000] := pairHits 29016063999 667 13 [(11,1),(7,1),(5,3),(3,3)] [2001,2000] [] b87_r0x0x1x1x0x b87_r0x0x1x1x1x
private theorem b87_r0x0x1x : hits 29016063999 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [29,28,87,260,144,3915,319,4784,377,2639,2001,2000] := pairHits 29016063999 29 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [29,28,87,260,144,3915,319,4784,377,2639] [2001,2000] b87_r0x0x1x0x b87_r0x0x1x1x
private theorem b87_r0x0x : hits 29016063999 1 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475,29,28,87,260,144,3915,319,4784,377,2639,2001,2000] := pairHits 29016063999 1 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475] [29,28,87,260,144,3915,319,4784,377,2639,2001,2000] b87_r0x0x0x b87_r0x0x1x
private theorem b87_r0x1x0x0x0x : hits 29016063999 89 [(11,1),(7,1),(5,3),(3,3)] = [89,88,800,1334,4004,623] := by decide +kernel
private theorem b87_r0x1x0x0x1x : hits 29016063999 1157 [(11,1),(7,1),(5,3),(3,3)] = [89088] := by decide +kernel
private theorem b87_r0x1x0x0x : hits 29016063999 89 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [89,88,800,1334,4004,623,89088] := pairHits 29016063999 89 13 [(11,1),(7,1),(5,3),(3,3)] [89,88,800,1334,4004,623] [89088] b87_r0x1x0x0x0x b87_r0x1x0x0x1x
private theorem b87_r0x1x0x1x0x : hits 29016063999 2047 [(11,1),(7,1),(5,3),(3,3)] = [2047] := by decide +kernel
private theorem b87_r0x1x0x1x1x : hits 29016063999 26611 [(11,1),(7,1),(5,3),(3,3)] = [133055] := by decide +kernel
private theorem b87_r0x1x0x1x : hits 29016063999 2047 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [2047,133055] := pairHits 29016063999 2047 13 [(11,1),(7,1),(5,3),(3,3)] [2047] [133055] b87_r0x1x0x1x0x b87_r0x1x0x1x1x
private theorem b87_r0x1x0x : hits 29016063999 89 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [89,88,800,1334,4004,623,89088,2047,133055] := pairHits 29016063999 89 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [89,88,800,1334,4004,623,89088] [2047,133055] b87_r0x1x0x0x b87_r0x1x0x1x
private theorem b87_r0x1x1x0x0x : hits 29016063999 2581 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r0x1x1x0x1x : hits 29016063999 33553 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r0x1x1x0x : hits 29016063999 2581 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 2581 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r0x1x1x0x0x b87_r0x1x1x0x1x
private theorem b87_r0x1x1x1x0x : hits 29016063999 59363 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r0x1x1x1x1x : hits 29016063999 771719 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r0x1x1x1x : hits 29016063999 59363 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 59363 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r0x1x1x1x0x b87_r0x1x1x1x1x
private theorem b87_r0x1x1x : hits 29016063999 2581 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 2581 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r0x1x1x0x b87_r0x1x1x1x
private theorem b87_r0x1x : hits 29016063999 89 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [89,88,800,1334,4004,623,89088,2047,133055] := pairHits 29016063999 89 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [89,88,800,1334,4004,623,89088,2047,133055] [] b87_r0x1x0x b87_r0x1x1x
private theorem b87_r0x : hits 29016063999 1 [(89,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475,29,28,87,260,144,3915,319,4784,377,2639,2001,2000,89,88,800,1334,4004,623,89088,2047,133055] := pairHits 29016063999 1 89 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475,29,28,87,260,144,3915,319,4784,377,2639,2001,2000] [89,88,800,1334,4004,623,89088,2047,133055] b87_r0x0x b87_r0x1x
private theorem b87_r1x0x0x0x0x : hits 29016063999 32029 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x0x0x1x : hits 29016063999 416377 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x0x0x : hits 29016063999 32029 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 32029 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x0x0x0x b87_r1x0x0x0x1x
private theorem b87_r1x0x0x1x0x : hits 29016063999 736667 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x0x1x1x : hits 29016063999 9576671 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x0x1x : hits 29016063999 736667 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 736667 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x0x1x0x b87_r1x0x0x1x1x
private theorem b87_r1x0x0x : hits 29016063999 32029 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 32029 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x0x0x b87_r1x0x0x1x
private theorem b87_r1x0x1x0x0x : hits 29016063999 928841 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x1x0x1x : hits 29016063999 12074933 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x1x0x : hits 29016063999 928841 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 928841 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x1x0x0x b87_r1x0x1x0x1x
private theorem b87_r1x0x1x1x0x : hits 29016063999 21363343 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x1x1x1x : hits 29016063999 277723459 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x0x1x1x : hits 29016063999 21363343 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 21363343 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x1x1x0x b87_r1x0x1x1x1x
private theorem b87_r1x0x1x : hits 29016063999 928841 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 928841 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x1x0x b87_r1x0x1x1x
private theorem b87_r1x0x : hits 29016063999 32029 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 32029 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x0x b87_r1x0x1x
private theorem b87_r1x1x0x0x0x : hits 29016063999 2850581 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x0x0x1x : hits 29016063999 37057553 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x0x0x : hits 29016063999 2850581 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 2850581 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x0x0x0x b87_r1x1x0x0x1x
private theorem b87_r1x1x0x1x0x : hits 29016063999 65563363 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x0x1x1x : hits 29016063999 852323719 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x0x1x : hits 29016063999 65563363 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 65563363 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x0x1x0x b87_r1x1x0x1x1x
private theorem b87_r1x1x0x : hits 29016063999 2850581 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 2850581 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x0x0x b87_r1x1x0x1x
private theorem b87_r1x1x1x0x0x : hits 29016063999 82666849 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x1x0x1x : hits 29016063999 1074669037 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x1x0x : hits 29016063999 82666849 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 82666849 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x1x0x0x b87_r1x1x1x0x1x
private theorem b87_r1x1x1x1x0x : hits 29016063999 1901337527 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x1x1x1x : hits 29016063999 24717387851 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b87_r1x1x1x1x : hits 29016063999 1901337527 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 1901337527 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x1x1x0x b87_r1x1x1x1x1x
private theorem b87_r1x1x1x : hits 29016063999 82666849 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 82666849 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x1x0x b87_r1x1x1x1x
private theorem b87_r1x1x : hits 29016063999 2850581 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 2850581 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x1x0x b87_r1x1x1x
private theorem b87_r1x : hits 29016063999 32029 [(89,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 29016063999 32029 89 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b87_r1x0x b87_r1x1x
private theorem b87_r : hits 29016063999 1 [(32029,1),(89,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475,29,28,87,260,144,3915,319,4784,377,2639,2001,2000,89,88,800,1334,4004,623,89088,2047,133055] := pairHits 29016063999 1 32029 [(89,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,7,6,21,20,63,35,104,175,174,11,10,32,99,55,54,275,7424,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,4095,4094,143,1287,1000,23,22,69,207,115,575,160,1449,252,299,896,7475,29,28,87,260,144,3915,319,4784,377,2639,2001,2000,89,88,800,1334,4004,623,89088,2047,133055] [] b87_r0x b87_r1x
private theorem found87 : ∃ m, A225399 m = 87 := by
  apply certify 87 29016063999 17 [(32029,1),(89,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime32029,prime89,prime29,prime23,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b87_r (by decide +kernel)

private theorem b88_r0x0x0x0x : hits 19706400 1 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714] := by decide +kernel
private theorem b88_r0x0x0x1x : hits 19706400 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [17,16,51,50,153,152,84,119,560,935,220,1104] := by decide +kernel
private theorem b88_r0x0x0x : hits 19706400 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104] := pairHits 19706400 1 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714] [17,16,51,50,153,152,84,119,560,935,220,1104] b88_r0x0x0x0x b88_r0x0x0x1x
private theorem b88_r0x0x1x0x : hits 19706400 19 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [19,18,56,170,95,285,475,132,399,1196,5984,209,208] := by decide +kernel
private theorem b88_r0x0x1x1x : hits 19706400 323 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [322,4199] := by decide +kernel
private theorem b88_r0x0x1x : hits 19706400 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199] := pairHits 19706400 19 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [19,18,56,170,95,285,475,132,399,1196,5984,209,208] [322,4199] b88_r0x0x1x0x b88_r0x0x1x1x
private theorem b88_r0x0x : hits 19706400 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104,19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199] := pairHits 19706400 1 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104] [19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199] b88_r0x0x0x b88_r0x0x1x
private theorem b88_r0x1x0x0x : hits 19706400 23 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [23,22,69,68,207,114,160,252,759,299,1495] := by decide +kernel
private theorem b88_r0x1x0x1x : hits 19706400 391 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [390,2736] := by decide +kernel
private theorem b88_r0x1x0x : hits 19706400 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [23,22,69,68,207,114,160,252,759,299,1495,390,2736] := pairHits 19706400 23 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [23,22,69,68,207,114,160,252,759,299,1495] [390,2736] b88_r0x1x0x0x b88_r0x1x0x1x
private theorem b88_r0x1x1x0x : hits 19706400 437 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [2184,3059] := by decide +kernel
private theorem b88_r0x1x1x1x : hits 19706400 7429 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r0x1x1x : hits 19706400 437 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [2184,3059] := pairHits 19706400 437 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [2184,3059] [] b88_r0x1x1x0x b88_r0x1x1x1x
private theorem b88_r0x1x : hits 19706400 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [23,22,69,68,207,114,160,252,759,299,1495,390,2736,2184,3059] := pairHits 19706400 23 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [23,22,69,68,207,114,160,252,759,299,1495,390,2736] [2184,3059] b88_r0x1x0x b88_r0x1x1x
private theorem b88_r0x : hits 19706400 1 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104,19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199,23,22,69,68,207,114,160,252,759,299,1495,390,2736,2184,3059] := pairHits 19706400 1 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104,19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199] [23,22,69,68,207,114,160,252,759,299,1495,390,2736,2184,3059] b88_r0x0x b88_r0x1x
private theorem b88_r1x0x0x0x : hits 19706400 7253 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x0x0x1x : hits 19706400 123301 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x0x0x : hits 19706400 7253 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 7253 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x0x0x0x b88_r1x0x0x1x
private theorem b88_r1x0x1x0x : hits 19706400 137807 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x0x1x1x : hits 19706400 2342719 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x0x1x : hits 19706400 137807 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 137807 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x0x1x0x b88_r1x0x1x1x
private theorem b88_r1x0x : hits 19706400 7253 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 7253 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x0x0x b88_r1x0x1x
private theorem b88_r1x1x0x0x : hits 19706400 166819 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x1x0x1x : hits 19706400 2835923 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x1x0x : hits 19706400 166819 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 166819 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x1x0x0x b88_r1x1x0x1x
private theorem b88_r1x1x1x0x : hits 19706400 3169561 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x1x1x1x : hits 19706400 53882537 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b88_r1x1x1x : hits 19706400 3169561 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 3169561 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x1x1x0x b88_r1x1x1x1x
private theorem b88_r1x1x : hits 19706400 166819 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 166819 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x1x0x b88_r1x1x1x
private theorem b88_r1x : hits 19706400 7253 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 19706400 7253 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b88_r1x0x b88_r1x1x
private theorem b88_r : hits 19706400 1 [(7253,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104,19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199,23,22,69,68,207,114,160,252,759,299,1495,390,2736,2184,3059] := pairHits 19706400 1 7253 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,75,224,7,6,21,20,35,34,104,175,11,10,33,32,99,55,494,275,77,76,230,13,12,39,38,65,2925,91,90,272,455,143,1287,714,17,16,51,50,153,152,84,119,560,935,220,1104,19,18,56,170,95,285,475,132,399,1196,5984,209,208,322,4199,23,22,69,68,207,114,160,252,759,299,1495,390,2736,2184,3059] [] b88_r0x b88_r1x
private theorem found88 : ∃ m, A225399 m = 88 := by
  apply certify 88 19706400 5 [(7253,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime7253,prime23,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b88_r (by decide +kernel)

private theorem b89_r0x0x0x0x : hits 110988800 1 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024] := by decide +kernel
private theorem b89_r0x0x0x1x : hits 110988800 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640] := by decide +kernel
private theorem b89_r0x0x0x : hits 110988800 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640] := pairHits 110988800 1 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024] [17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640] b89_r0x0x0x0x b89_r0x0x0x1x
private theorem b89_r0x0x1x0x : hits 110988800 23 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [23,22,69,68,207,115,575,160,1449,252,299,896,1495] := by decide +kernel
private theorem b89_r0x0x1x1x : hits 110988800 391 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [390,3519] := by decide +kernel
private theorem b89_r0x0x1x : hits 110988800 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519] := pairHits 110988800 23 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [23,22,69,68,207,115,575,160,1449,252,299,896,1495] [390,3519] b89_r0x0x1x0x b89_r0x0x1x1x
private theorem b89_r0x0x : hits 110988800 1 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640,23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519] := pairHits 110988800 1 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640] [23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519] b89_r0x0x0x b89_r0x0x1x
private theorem b89_r0x1x0x0x : hits 110988800 29 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [29,28,87,260,144,2175,203,319,4784,2639] := by decide +kernel
private theorem b89_r0x1x0x1x : hits 110988800 493 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [2464,3450] := by decide +kernel
private theorem b89_r0x1x0x : hits 110988800 29 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [29,28,87,260,144,2175,203,319,4784,2639,2464,3450] := pairHits 110988800 29 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [29,28,87,260,144,2175,203,319,4784,2639] [2464,3450] b89_r0x1x0x0x b89_r0x1x0x1x
private theorem b89_r0x1x1x0x : hits 110988800 667 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [2001] := by decide +kernel
private theorem b89_r0x1x1x1x : hits 110988800 11339 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r0x1x1x : hits 110988800 667 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [2001] := pairHits 110988800 667 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [2001] [] b89_r0x1x1x0x b89_r0x1x1x1x
private theorem b89_r0x1x : hits 110988800 29 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [29,28,87,260,144,2175,203,319,4784,2639,2464,3450,2001] := pairHits 110988800 29 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [29,28,87,260,144,2175,203,319,4784,2639,2464,3450] [2001] b89_r0x1x0x b89_r0x1x1x
private theorem b89_r0x : hits 110988800 1 [(29,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640,23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519,29,28,87,260,144,2175,203,319,4784,2639,2464,3450,2001] := pairHits 110988800 1 29 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640,23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519] [29,28,87,260,144,2175,203,319,4784,2639,2464,3450,2001] b89_r0x0x b89_r0x1x
private theorem b89_r1x0x0x0x : hits 110988800 9421 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x0x0x1x : hits 110988800 160157 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x0x0x : hits 110988800 9421 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 9421 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x0x0x0x b89_r1x0x0x1x
private theorem b89_r1x0x1x0x : hits 110988800 216683 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x0x1x1x : hits 110988800 3683611 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x0x1x : hits 110988800 216683 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 216683 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x0x1x0x b89_r1x0x1x1x
private theorem b89_r1x0x : hits 110988800 9421 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 9421 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x0x0x b89_r1x0x1x
private theorem b89_r1x1x0x0x : hits 110988800 273209 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x1x0x1x : hits 110988800 4644553 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x1x0x : hits 110988800 273209 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 273209 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x1x0x0x b89_r1x1x0x1x
private theorem b89_r1x1x1x0x : hits 110988800 6283807 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x1x1x1x : hits 110988800 106824719 [(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := by decide +kernel
private theorem b89_r1x1x1x : hits 110988800 6283807 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 6283807 17 [(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x1x1x0x b89_r1x1x1x1x
private theorem b89_r1x1x : hits 110988800 273209 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 273209 23 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x1x0x b89_r1x1x1x
private theorem b89_r1x : hits 110988800 9421 [(29,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [] := pairHits 110988800 9421 29 [(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [] [] b89_r1x0x b89_r1x1x
private theorem b89_r : hits 110988800 1 [(9421,1),(29,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] = [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640,23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519,29,28,87,260,144,2175,203,319,4784,2639,2464,3450,2001] := pairHits 110988800 1 9421 [(29,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)] [3,2,9,8,5,4,15,14,45,44,25,24,224,7,6,21,20,63,35,34,104,175,174,11,10,33,32,99,55,275,77,231,230,384,13,12,39,116,65,64,91,90,272,143,1287,714,25024,17,16,51,50,153,84,255,1275,119,560,935,220,1104,4640,23,22,69,68,207,115,575,160,1449,252,299,896,1495,390,3519,29,28,87,260,144,2175,203,319,4784,2639,2464,3450,2001] [] b89_r0x b89_r1x
private theorem found89 : ∃ m, A225399 m = 89 := by
  apply certify 89 110988800 9 [(9421,1),(29,1),(23,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime9421,prime29,prime23,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b89_r (by decide +kernel)

private theorem b90_r0x0x0x0x : hits 7648640 1 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714] := by decide +kernel
private theorem b90_r0x0x0x1x : hits 7648640 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [17,16,51,153,152,84,119,594,560,935,221,220,2431] := by decide +kernel
private theorem b90_r0x0x0x : hits 7648640 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431] := pairHits 7648640 1 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714] [17,16,51,153,152,84,119,594,560,935,221,220,2431] b90_r0x0x0x0x b90_r0x0x0x1x
private theorem b90_r0x0x1x0x : hits 7648640 19 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584] := by decide +kernel
private theorem b90_r0x0x1x1x : hits 7648640 323 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [3552] := by decide +kernel
private theorem b90_r0x0x1x : hits 7648640 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552] := pairHits 7648640 19 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584] [3552] b90_r0x0x1x0x b90_r0x0x1x1x
private theorem b90_r0x0x : hits 7648640 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431,19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552] := pairHits 7648640 1 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431] [19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552] b90_r0x0x0x b90_r0x0x1x
private theorem b90_r0x1x0x0x : hits 7648640 37 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [37,36,111,110,1664,259,407,480,3366] := by decide +kernel
private theorem b90_r0x1x0x1x : hits 7648640 629 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [629,5660] := by decide +kernel
private theorem b90_r0x1x0x : hits 7648640 37 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [37,36,111,110,1664,259,407,480,3366,629,5660] := pairHits 7648640 37 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [37,36,111,110,1664,259,407,480,3366] [629,5660] b90_r0x1x0x0x b90_r0x1x0x1x
private theorem b90_r0x1x1x0x : hits 7648640 703 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [703,702,45695] := by decide +kernel
private theorem b90_r0x1x1x1x : hits 7648640 11951 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b90_r0x1x1x : hits 7648640 703 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [703,702,45695] := pairHits 7648640 703 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [703,702,45695] [] b90_r0x1x1x0x b90_r0x1x1x1x
private theorem b90_r0x1x : hits 7648640 37 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [37,36,111,110,1664,259,407,480,3366,629,5660,703,702,45695] := pairHits 7648640 37 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [37,36,111,110,1664,259,407,480,3366,629,5660] [703,702,45695] b90_r0x1x0x b90_r0x1x1x
private theorem b90_r0x : hits 7648640 1 [(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431,19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552,37,36,111,110,1664,259,407,480,3366,629,5660,703,702,45695] := pairHits 7648640 1 37 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431,19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552] [37,36,111,110,1664,259,407,480,3366,629,5660,703,702,45695] b90_r0x0x b90_r0x1x
private theorem b90_r1x0x0x0x : hits 7648640 283 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [1980] := by decide +kernel
private theorem b90_r1x0x0x1x : hits 7648640 4811 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [4810] := by decide +kernel
private theorem b90_r1x0x0x : hits 7648640 283 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [1980,4810] := pairHits 7648640 283 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [1980] [4810] b90_r1x0x0x0x b90_r1x0x0x1x
private theorem b90_r1x0x1x0x : hits 7648640 5377 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b90_r1x0x1x1x : hits 7648640 91409 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b90_r1x0x1x : hits 7648640 5377 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 7648640 5377 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b90_r1x0x1x0x b90_r1x0x1x1x
private theorem b90_r1x0x : hits 7648640 283 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [1980,4810] := pairHits 7648640 283 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [1980,4810] [] b90_r1x0x0x b90_r1x0x1x
private theorem b90_r1x1x0x0x : hits 7648640 10471 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [10471] := by decide +kernel
private theorem b90_r1x1x0x1x : hits 7648640 178007 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b90_r1x1x0x : hits 7648640 10471 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [10471] := pairHits 7648640 10471 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [10471] [] b90_r1x1x0x0x b90_r1x1x0x1x
private theorem b90_r1x1x1x0x : hits 7648640 198949 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b90_r1x1x1x1x : hits 7648640 3382133 [(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := by decide +kernel
private theorem b90_r1x1x1x : hits 7648640 198949 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [] := pairHits 7648640 198949 17 [(13,1),(11,1),(7,1),(5,1),(3,3)] [] [] b90_r1x1x1x0x b90_r1x1x1x1x
private theorem b90_r1x1x : hits 7648640 10471 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [10471] := pairHits 7648640 10471 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [10471] [] b90_r1x1x0x b90_r1x1x1x
private theorem b90_r1x : hits 7648640 283 [(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [1980,4810,10471] := pairHits 7648640 283 37 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [1980,4810] [10471] b90_r1x0x b90_r1x1x
private theorem b90_r : hits 7648640 1 [(283,1),(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431,19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552,37,36,111,110,1664,259,407,480,3366,629,5660,703,702,45695,1980,4810,10471] := pairHits 7648640 1 283 [(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,135,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,384,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,221,220,2431,19,18,56,170,95,285,132,665,5984,209,208,740,1728,13584,3552,37,36,111,110,1664,259,407,480,3366,629,5660,703,702,45695] [1980,4810,10471] b90_r0x b90_r1x
private theorem found90 : ∃ m, A225399 m = 90 := by
  apply certify 90 7648640 7 [(283,1),(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime283,prime37,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b90_r (by decide +kernel)

private theorem b91_r0x0x0x0x : hits 1949696000 1 [(7,1),(53,2),(5,3),(3,4)] = [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624] := by decide +kernel
private theorem b91_r0x0x0x1x : hits 1949696000 11 [(7,1),(53,2),(5,3),(3,4)] = [11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080] := by decide +kernel
private theorem b91_r0x0x0x : hits 1949696000 1 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080] := pairHits 1949696000 1 11 [(7,1),(53,2),(5,3),(3,4)] [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624] [11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080] b91_r0x0x0x0x b91_r0x0x0x1x
private theorem b91_r0x0x1x0x : hits 1949696000 17 [(7,1),(53,2),(5,3),(3,4)] = [17,16,50,153,152,84,255,2295,424,901,900,119,594] := by decide +kernel
private theorem b91_r0x0x1x1x : hits 1949696000 187 [(7,1),(53,2),(5,3),(3,4)] = [560,4674] := by decide +kernel
private theorem b91_r0x0x1x : hits 1949696000 17 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674] := pairHits 1949696000 17 11 [(7,1),(53,2),(5,3),(3,4)] [17,16,50,153,152,84,255,2295,424,901,900,119,594] [560,4674] b91_r0x0x1x0x b91_r0x0x1x1x
private theorem b91_r0x0x : hits 1949696000 1 [(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080,17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674] := pairHits 1949696000 1 17 [(11,1),(7,1),(53,2),(5,3),(3,4)] [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080] [17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674] b91_r0x0x0x b91_r0x0x1x
private theorem b91_r0x1x0x0x : hits 1949696000 19 [(7,1),(53,2),(5,3),(3,4)] = [19,18,56,170,512,1539,95,475,2375,1007,132,399,5984] := by decide +kernel
private theorem b91_r0x1x0x1x : hits 1949696000 209 [(7,1),(53,2),(5,3),(3,4)] = [209] := by decide +kernel
private theorem b91_r0x1x0x : hits 1949696000 19 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209] := pairHits 1949696000 19 11 [(7,1),(53,2),(5,3),(3,4)] [19,18,56,170,512,1539,95,475,2375,1007,132,399,5984] [209] b91_r0x1x0x0x b91_r0x1x0x1x
private theorem b91_r0x1x1x0x : hits 1949696000 323 [(7,1),(53,2),(5,3),(3,4)] = [323,6783] := by decide +kernel
private theorem b91_r0x1x1x1x : hits 1949696000 3553 [(7,1),(53,2),(5,3),(3,4)] = [] := by decide +kernel
private theorem b91_r0x1x1x : hits 1949696000 323 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [323,6783] := pairHits 1949696000 323 11 [(7,1),(53,2),(5,3),(3,4)] [323,6783] [] b91_r0x1x1x0x b91_r0x1x1x1x
private theorem b91_r0x1x : hits 1949696000 19 [(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209,323,6783] := pairHits 1949696000 19 17 [(11,1),(7,1),(53,2),(5,3),(3,4)] [19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209] [323,6783] b91_r0x1x0x b91_r0x1x1x
private theorem b91_r0x : hits 1949696000 1 [(19,1),(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080,17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674,19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209,323,6783] := pairHits 1949696000 1 19 [(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080,17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674] [19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209,323,6783] b91_r0x0x b91_r0x1x
private theorem b91_r1x0x0x0x : hits 1949696000 41 [(7,1),(53,2),(5,3),(3,4)] = [41,40,204,615,1025,1024,287,2583] := by decide +kernel
private theorem b91_r1x0x0x1x : hits 1949696000 451 [(7,1),(53,2),(5,3),(3,4)] = [450] := by decide +kernel
private theorem b91_r1x0x0x : hits 1949696000 41 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [41,40,204,615,1025,1024,287,2583,450] := pairHits 1949696000 41 11 [(7,1),(53,2),(5,3),(3,4)] [41,40,204,615,1025,1024,287,2583] [450] b91_r1x0x0x0x b91_r1x0x0x1x
private theorem b91_r1x0x1x0x : hits 1949696000 697 [(7,1),(53,2),(5,3),(3,4)] = [2090] := by decide +kernel
private theorem b91_r1x0x1x1x : hits 1949696000 7667 [(7,1),(53,2),(5,3),(3,4)] = [] := by decide +kernel
private theorem b91_r1x0x1x : hits 1949696000 697 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [2090] := pairHits 1949696000 697 11 [(7,1),(53,2),(5,3),(3,4)] [2090] [] b91_r1x0x1x0x b91_r1x0x1x1x
private theorem b91_r1x0x : hits 1949696000 41 [(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [41,40,204,615,1025,1024,287,2583,450,2090] := pairHits 1949696000 41 17 [(11,1),(7,1),(53,2),(5,3),(3,4)] [41,40,204,615,1025,1024,287,2583,450] [2090] b91_r1x0x0x b91_r1x0x1x
private theorem b91_r1x1x0x0x : hits 1949696000 779 [(7,1),(53,2),(5,3),(3,4)] = [] := by decide +kernel
private theorem b91_r1x1x0x1x : hits 1949696000 8569 [(7,1),(53,2),(5,3),(3,4)] = [8568] := by decide +kernel
private theorem b91_r1x1x0x : hits 1949696000 779 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [8568] := pairHits 1949696000 779 11 [(7,1),(53,2),(5,3),(3,4)] [] [8568] b91_r1x1x0x0x b91_r1x1x0x1x
private theorem b91_r1x1x1x0x : hits 1949696000 13243 [(7,1),(53,2),(5,3),(3,4)] = [] := by decide +kernel
private theorem b91_r1x1x1x1x : hits 1949696000 145673 [(7,1),(53,2),(5,3),(3,4)] = [] := by decide +kernel
private theorem b91_r1x1x1x : hits 1949696000 13243 [(11,1),(7,1),(53,2),(5,3),(3,4)] = [] := pairHits 1949696000 13243 11 [(7,1),(53,2),(5,3),(3,4)] [] [] b91_r1x1x1x0x b91_r1x1x1x1x
private theorem b91_r1x1x : hits 1949696000 779 [(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [8568] := pairHits 1949696000 779 17 [(11,1),(7,1),(53,2),(5,3),(3,4)] [8568] [] b91_r1x1x0x b91_r1x1x1x
private theorem b91_r1x : hits 1949696000 41 [(19,1),(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [41,40,204,615,1025,1024,287,2583,450,2090,8568] := pairHits 1949696000 41 19 [(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] [41,40,204,615,1025,1024,287,2583,450,2090] [8568] b91_r1x0x b91_r1x1x
private theorem b91_r : hits 1949696000 1 [(41,1),(19,1),(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] = [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080,17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674,19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209,323,6783,41,40,204,615,1025,1024,287,2583,450,2090,8568] := pairHits 1949696000 1 41 [(19,1),(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)] [3,2,9,8,27,81,80,5,4,15,14,44,135,24,75,224,125,374,53,159,476,265,264,70224,7,6,21,20,63,189,35,34,105,175,2624,11,10,33,32,99,55,54,164,1484,1749,5247,76,384,4080,17,16,50,153,152,84,255,2295,424,901,900,119,594,560,4674,19,18,56,170,512,1539,95,475,2375,1007,132,399,5984,209,323,6783] [41,40,204,615,1025,1024,287,2583,450,2090,8568] b91_r0x b91_r1x
private theorem found91 : ∃ m, A225399 m = 91 := by
  apply certify 91 1949696000 17 [(41,1),(19,1),(17,1),(11,1),(7,1),(53,2),(5,3),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime41,prime19,prime17,prime11,prime7,prime53,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b91_r (by decide +kernel)

private theorem b92_r0x0x0x0x : hits 992625920 1 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364] := by decide +kernel
private theorem b92_r0x0x0x1x : hits 992625920 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [17,16,51,153,186,560,84,255,935,119,594,220,4640] := by decide +kernel
private theorem b92_r0x0x0x : hits 992625920 1 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640] := pairHits 992625920 1 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364] [17,16,51,153,186,560,84,255,935,119,594,220,4640] b92_r0x0x0x0x b92_r0x0x0x1x
private theorem b92_r0x0x1x0x : hits 992625920 29 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639] := by decide +kernel
private theorem b92_r0x0x1x1x : hits 992625920 493 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [2464] := by decide +kernel
private theorem b92_r0x0x1x : hits 992625920 29 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464] := pairHits 992625920 29 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639] [2464] b92_r0x0x1x0x b92_r0x0x1x1x
private theorem b92_r0x0x : hits 992625920 1 [(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640,29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464] := pairHits 992625920 1 29 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640] [29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464] b92_r0x0x0x b92_r0x0x1x
private theorem b92_r0x1x0x0x : hits 992625920 31 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [31,30,279,340,155,154,464,216,11934,1209,10880,2015] := by decide +kernel
private theorem b92_r0x1x0x1x : hits 992625920 527 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [527] := by decide +kernel
private theorem b92_r0x1x0x : hits 992625920 31 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [31,30,279,340,155,154,464,216,11934,1209,10880,2015,527] := pairHits 992625920 31 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [31,30,279,340,155,154,464,216,11934,1209,10880,2015] [527] b92_r0x1x0x0x b92_r0x1x0x1x
private theorem b92_r0x1x1x0x : hits 992625920 899 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [6292] := by decide +kernel
private theorem b92_r0x1x1x1x : hits 992625920 15283 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r0x1x1x : hits 992625920 899 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [6292] := pairHits 992625920 899 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [6292] [] b92_r0x1x1x0x b92_r0x1x1x1x
private theorem b92_r0x1x : hits 992625920 31 [(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [31,30,279,340,155,154,464,216,11934,1209,10880,2015,527,6292] := pairHits 992625920 31 29 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [31,30,279,340,155,154,464,216,11934,1209,10880,2015,527] [6292] b92_r0x1x0x b92_r0x1x1x
private theorem b92_r0x : hits 992625920 1 [(31,1),(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640,29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464,31,30,279,340,155,154,464,216,11934,1209,10880,2015,527,6292] := pairHits 992625920 1 31 [(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640,29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464] [31,30,279,340,155,154,464,216,11934,1209,10880,2015,527,6292] b92_r0x0x b92_r0x1x
private theorem b92_r1x0x0x0x : hits 992625920 56473 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x0x0x1x : hits 992625920 960041 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x0x0x : hits 992625920 56473 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 56473 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x0x0x0x b92_r1x0x0x1x
private theorem b92_r1x0x1x0x : hits 992625920 1637717 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x0x1x1x : hits 992625920 27841189 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x0x1x : hits 992625920 1637717 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 1637717 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x0x1x0x b92_r1x0x1x1x
private theorem b92_r1x0x : hits 992625920 56473 [(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 56473 29 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x0x0x b92_r1x0x1x
private theorem b92_r1x1x0x0x : hits 992625920 1750663 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x1x0x1x : hits 992625920 29761271 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x1x0x : hits 992625920 1750663 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 1750663 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x1x0x0x b92_r1x1x0x1x
private theorem b92_r1x1x1x0x : hits 992625920 50769227 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x1x1x1x : hits 992625920 863076859 [(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := by decide +kernel
private theorem b92_r1x1x1x : hits 992625920 50769227 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 50769227 17 [(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x1x1x0x b92_r1x1x1x1x
private theorem b92_r1x1x : hits 992625920 1750663 [(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 1750663 29 [(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x1x0x b92_r1x1x1x
private theorem b92_r1x : hits 992625920 56473 [(31,1),(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [] := pairHits 992625920 56473 31 [(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [] [] b92_r1x0x b92_r1x1x
private theorem b92_r : hits 992625920 1 [(56473,1),(31,1),(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] = [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640,29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464,31,30,279,340,155,154,464,216,11934,1209,10880,2015,527,6292] := pairHits 992625920 1 56473 [(31,1),(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)] [3,2,9,8,27,26,80,11,10,33,32,120,363,1088,5,4,15,14,44,135,405,55,54,495,7,6,21,20,63,62,77,231,2079,35,34,104,384,13,12,39,116,351,1053,143,65,64,714,90,272,1364,17,16,51,153,186,560,84,255,935,119,594,220,4640,29,28,87,260,319,3509,144,434,203,2232,27404,377,20735,2639,2464,31,30,279,340,155,154,464,216,11934,1209,10880,2015,527,6292] [] b92_r0x b92_r1x
private theorem found92 : ∃ m, A225399 m = 92 := by
  apply certify 92 992625920 8 [(56473,1),(31,1),(29,1),(17,1),(13,1),(7,1),(5,1),(11,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime56473,prime31,prime29,prime17,prime13,prime7,prime5,prime11,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b92_r (by decide +kernel)

private theorem b93_r0x0x0x0x0x : hits 7392383999 1 [(11,1),(7,1),(5,3),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384] := by decide +kernel
private theorem b93_r0x0x0x0x1x : hits 7392383999 13 [(11,1),(7,1),(5,3),(3,4)] = [13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000] := by decide +kernel
private theorem b93_r0x0x0x0x : hits 7392383999 1 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000] := pairHits 7392383999 1 13 [(11,1),(7,1),(5,3),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384] [13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000] b93_r0x0x0x0x0x b93_r0x0x0x0x1x
private theorem b93_r0x0x0x1x0x : hits 7392383999 23 [(11,1),(7,1),(5,3),(3,4)] = [23,22,69,207,620,575,161,160,805,252,1264] := by decide +kernel
private theorem b93_r0x0x0x1x1x : hits 7392383999 299 [(11,1),(7,1),(5,3),(3,4)] = [299,896] := by decide +kernel
private theorem b93_r0x0x0x1x : hits 7392383999 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [23,22,69,207,620,575,161,160,805,252,1264,299,896] := pairHits 7392383999 23 13 [(11,1),(7,1),(5,3),(3,4)] [23,22,69,207,620,575,161,160,805,252,1264] [299,896] b93_r0x0x0x1x0x b93_r0x0x0x1x1x
private theorem b93_r0x0x0x : hits 7392383999 1 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896] := pairHits 7392383999 1 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000] [23,22,69,207,620,575,161,160,805,252,1264,299,896] b93_r0x0x0x0x b93_r0x0x0x1x
private theorem b93_r0x0x1x0x0x : hits 7392383999 31 [(11,1),(7,1),(5,3),(3,4)] = [31,30,92,279,155,154,4185,216,650,1023] := by decide +kernel
private theorem b93_r0x0x1x0x1x : hits 7392383999 403 [(11,1),(7,1),(5,3),(3,4)] = [2015,453375] := by decide +kernel
private theorem b93_r0x0x1x0x : hits 7392383999 31 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [31,30,92,279,155,154,4185,216,650,1023,2015,453375] := pairHits 7392383999 31 13 [(11,1),(7,1),(5,3),(3,4)] [31,30,92,279,155,154,4185,216,650,1023] [2015,453375] b93_r0x0x1x0x0x b93_r0x0x1x0x1x
private theorem b93_r0x0x1x1x0x : hits 7392383999 713 [(11,1),(7,1),(5,3),(3,4)] = [19250,3564,4991] := by decide +kernel
private theorem b93_r0x0x1x1x1x : hits 7392383999 9269 [(11,1),(7,1),(5,3),(3,4)] = [27807] := by decide +kernel
private theorem b93_r0x0x1x1x : hits 7392383999 713 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [19250,3564,4991,27807] := pairHits 7392383999 713 13 [(11,1),(7,1),(5,3),(3,4)] [19250,3564,4991] [27807] b93_r0x0x1x1x0x b93_r0x0x1x1x1x
private theorem b93_r0x0x1x : hits 7392383999 31 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807] := pairHits 7392383999 31 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [31,30,92,279,155,154,4185,216,650,1023,2015,453375] [19250,3564,4991,27807] b93_r0x0x1x0x b93_r0x0x1x1x
private theorem b93_r0x0x : hits 7392383999 1 [(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896,31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807] := pairHits 7392383999 1 31 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896] [31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807] b93_r0x0x0x b93_r0x0x1x
private theorem b93_r0x1x0x0x0x : hits 7392383999 79 [(11,1),(7,1),(5,3),(3,4)] = [79,78,6399,395,552,13824,868] := by decide +kernel
private theorem b93_r0x1x0x0x1x : hits 7392383999 1027 [(11,1),(7,1),(5,3),(3,4)] = [3080] := by decide +kernel
private theorem b93_r0x1x0x0x : hits 7392383999 79 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [79,78,6399,395,552,13824,868,3080] := pairHits 7392383999 79 13 [(11,1),(7,1),(5,3),(3,4)] [79,78,6399,395,552,13824,868] [3080] b93_r0x1x0x0x0x b93_r0x1x0x0x1x
private theorem b93_r0x1x0x1x0x : hits 7392383999 1817 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r0x1x0x1x1x : hits 7392383999 23621 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r0x1x0x1x : hits 7392383999 1817 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 1817 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r0x1x0x1x0x b93_r0x1x0x1x1x
private theorem b93_r0x1x0x : hits 7392383999 79 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [79,78,6399,395,552,13824,868,3080] := pairHits 7392383999 79 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [79,78,6399,395,552,13824,868,3080] [] b93_r0x1x0x0x b93_r0x1x0x1x
private theorem b93_r0x1x1x0x0x : hits 7392383999 2449 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r0x1x1x0x1x : hits 7392383999 31837 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r0x1x1x0x : hits 7392383999 2449 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 2449 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r0x1x1x0x0x b93_r0x1x1x0x1x
private theorem b93_r0x1x1x1x0x : hits 7392383999 56327 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r0x1x1x1x1x : hits 7392383999 732251 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r0x1x1x1x : hits 7392383999 56327 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 56327 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r0x1x1x1x0x b93_r0x1x1x1x1x
private theorem b93_r0x1x1x : hits 7392383999 2449 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 2449 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r0x1x1x0x b93_r0x1x1x1x
private theorem b93_r0x1x : hits 7392383999 79 [(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [79,78,6399,395,552,13824,868,3080] := pairHits 7392383999 79 31 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [79,78,6399,395,552,13824,868,3080] [] b93_r0x1x0x b93_r0x1x1x
private theorem b93_r0x : hits 7392383999 1 [(79,1),(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896,31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807,79,78,6399,395,552,13824,868,3080] := pairHits 7392383999 1 79 [(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896,31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807] [79,78,6399,395,552,13824,868,3080] b93_r0x0x b93_r0x1x
private theorem b93_r1x0x0x0x0x : hits 7392383999 93481 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x0x0x1x : hits 7392383999 1215253 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x0x0x : hits 7392383999 93481 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 93481 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x0x0x0x b93_r1x0x0x0x1x
private theorem b93_r1x0x0x1x0x : hits 7392383999 2150063 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x0x1x1x : hits 7392383999 27950819 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x0x1x : hits 7392383999 2150063 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 2150063 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x0x1x0x b93_r1x0x0x1x1x
private theorem b93_r1x0x0x : hits 7392383999 93481 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 93481 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x0x0x b93_r1x0x0x1x
private theorem b93_r1x0x1x0x0x : hits 7392383999 2897911 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x1x0x1x : hits 7392383999 37672843 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x1x0x : hits 7392383999 2897911 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 2897911 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x1x0x0x b93_r1x0x1x0x1x
private theorem b93_r1x0x1x1x0x : hits 7392383999 66651953 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x1x1x1x : hits 7392383999 866475389 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x0x1x1x : hits 7392383999 66651953 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 66651953 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x1x1x0x b93_r1x0x1x1x1x
private theorem b93_r1x0x1x : hits 7392383999 2897911 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 2897911 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x1x0x b93_r1x0x1x1x
private theorem b93_r1x0x : hits 7392383999 93481 [(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 93481 31 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x0x b93_r1x0x1x
private theorem b93_r1x1x0x0x0x : hits 7392383999 7384999 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x0x0x1x : hits 7392383999 96004987 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x0x0x : hits 7392383999 7384999 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 7384999 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x0x0x0x b93_r1x1x0x0x1x
private theorem b93_r1x1x0x1x0x : hits 7392383999 169854977 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x0x1x1x : hits 7392383999 2208114701 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x0x1x : hits 7392383999 169854977 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 169854977 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x0x1x0x b93_r1x1x0x1x1x
private theorem b93_r1x1x0x : hits 7392383999 7384999 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 7384999 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x0x0x b93_r1x1x0x1x
private theorem b93_r1x1x1x0x0x : hits 7392383999 228934969 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x1x0x1x : hits 7392383999 2976154597 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x1x0x : hits 7392383999 228934969 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 228934969 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x1x0x0x b93_r1x1x1x0x1x
private theorem b93_r1x1x1x1x0x : hits 7392383999 5265504287 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x1x1x1x : hits 7392383999 68451555731 [(11,1),(7,1),(5,3),(3,4)] = [] := by decide +kernel
private theorem b93_r1x1x1x1x : hits 7392383999 5265504287 [(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 5265504287 13 [(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x1x1x0x b93_r1x1x1x1x1x
private theorem b93_r1x1x1x : hits 7392383999 228934969 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 228934969 23 [(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x1x0x b93_r1x1x1x1x
private theorem b93_r1x1x : hits 7392383999 7384999 [(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 7384999 31 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x1x0x b93_r1x1x1x
private theorem b93_r1x : hits 7392383999 93481 [(79,1),(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [] := pairHits 7392383999 93481 79 [(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [] [] b93_r1x0x b93_r1x1x
private theorem b93_r : hits 7392383999 1 [(93481,1),(79,1),(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896,31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807,79,78,6399,395,552,13824,868,3080] := pairHits 7392383999 1 93481 [(79,1),(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,45,44,25,24,224,2024,125,124,7,6,21,20,63,62,35,104,315,175,11,10,32,99,55,54,495,275,77,230,2079,384,13,12,39,351,350,65,64,324,91,90,1364,11375,143,1287,1000,23,22,69,207,620,575,161,160,805,252,1264,299,896,31,30,92,279,155,154,4185,216,650,1023,2015,453375,19250,3564,4991,27807,79,78,6399,395,552,13824,868,3080] [] b93_r0x b93_r1x
private theorem found93 : ∃ m, A225399 m = 93 := by
  apply certify 93 7392383999 10 [(93481,1),(79,1),(31,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime93481,prime79,prime31,prime23,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b93_r (by decide +kernel)

private theorem b94_r0x0x0x0x : hits 19418399 1 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143] := by decide +kernel
private theorem b94_r0x0x0x1x : hits 19418399 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [19,18,57,56,95,285,132,399,209,208,5642,1044,247] := by decide +kernel
private theorem b94_r0x0x0x : hits 19418399 1 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247] := pairHits 19418399 1 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143] [19,18,57,56,95,285,132,399,209,208,5642,1044,247] b94_r0x0x0x0x b94_r0x0x0x1x
private theorem b94_r0x0x1x0x : hits 19418399 29 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [29,28,87,260,144,434,608,1595,2232,377,9424,2639] := by decide +kernel
private theorem b94_r0x0x1x1x : hits 19418399 551 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [550,4959] := by decide +kernel
private theorem b94_r0x0x1x : hits 19418399 29 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959] := pairHits 19418399 29 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [29,28,87,260,144,434,608,1595,2232,377,9424,2639] [550,4959] b94_r0x0x1x0x b94_r0x0x1x1x
private theorem b94_r0x0x : hits 19418399 1 [(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247,29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959] := pairHits 19418399 1 29 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247] [29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959] b94_r0x0x0x b94_r0x0x1x
private theorem b94_r0x1x0x0x : hits 19418399 31 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [31,30,279,836,155,154,464,216,650,341,2015,13299] := by decide +kernel
private theorem b94_r0x1x0x1x : hits 19418399 589 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [7656] := by decide +kernel
private theorem b94_r0x1x0x : hits 19418399 31 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [31,30,279,836,155,154,464,216,650,341,2015,13299,7656] := pairHits 19418399 31 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [31,30,279,836,155,154,464,216,650,341,2015,13299] [7656] b94_r0x1x0x0x b94_r0x1x0x1x
private theorem b94_r0x1x1x0x : hits 19418399 899 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [899] := by decide +kernel
private theorem b94_r0x1x1x1x : hits 19418399 17081 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r0x1x1x : hits 19418399 899 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [899] := pairHits 19418399 899 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [899] [] b94_r0x1x1x0x b94_r0x1x1x1x
private theorem b94_r0x1x : hits 19418399 31 [(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [31,30,279,836,155,154,464,216,650,341,2015,13299,7656,899] := pairHits 19418399 31 29 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [31,30,279,836,155,154,464,216,650,341,2015,13299,7656] [899] b94_r0x1x0x b94_r0x1x1x
private theorem b94_r0x : hits 19418399 1 [(31,1),(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247,29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959,31,30,279,836,155,154,464,216,650,341,2015,13299,7656,899] := pairHits 19418399 1 31 [(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247,29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959] [31,30,279,836,155,154,464,216,650,341,2015,13299,7656,899] b94_r0x0x b94_r0x1x
private theorem b94_r1x0x0x0x : hits 19418399 1021 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [5104,15314,11231] := by decide +kernel
private theorem b94_r1x0x0x1x : hits 19418399 19399 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x0x0x : hits 19418399 1021 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [5104,15314,11231] := pairHits 19418399 1021 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [5104,15314,11231] [] b94_r1x0x0x0x b94_r1x0x0x1x
private theorem b94_r1x0x1x0x : hits 19418399 29609 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x0x1x1x : hits 19418399 562571 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x0x1x : hits 19418399 29609 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := pairHits 19418399 29609 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [] [] b94_r1x0x1x0x b94_r1x0x1x1x
private theorem b94_r1x0x : hits 19418399 1021 [(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [5104,15314,11231] := pairHits 19418399 1021 29 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [5104,15314,11231] [] b94_r1x0x0x b94_r1x0x1x
private theorem b94_r1x1x0x0x : hits 19418399 31651 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x1x0x1x : hits 19418399 601369 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x1x0x : hits 19418399 31651 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := pairHits 19418399 31651 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [] [] b94_r1x1x0x0x b94_r1x1x0x1x
private theorem b94_r1x1x1x0x : hits 19418399 917879 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x1x1x1x : hits 19418399 17439701 [(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := by decide +kernel
private theorem b94_r1x1x1x : hits 19418399 917879 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := pairHits 19418399 917879 19 [(13,1),(11,1),(7,1),(5,2),(3,3)] [] [] b94_r1x1x1x0x b94_r1x1x1x1x
private theorem b94_r1x1x : hits 19418399 31651 [(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [] := pairHits 19418399 31651 29 [(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [] [] b94_r1x1x0x b94_r1x1x1x
private theorem b94_r1x : hits 19418399 1021 [(31,1),(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [5104,15314,11231] := pairHits 19418399 1021 31 [(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [5104,15314,11231] [] b94_r1x0x b94_r1x1x
private theorem b94_r : hits 19418399 1 [(1021,1),(31,1),(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] = [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247,29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959,31,30,279,836,155,154,464,216,650,341,2015,13299,7656,899,5104,15314,11231] := pairHits 19418399 1 1021 [(31,1),(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)] [3,2,9,8,27,26,5,4,15,14,44,25,24,75,224,7,6,21,20,62,189,35,104,175,174,11,10,32,99,55,54,495,494,77,76,231,2079,13,12,39,38,116,351,350,65,2925,90,455,1364,143,19,18,57,56,95,285,132,399,209,208,5642,1044,247,29,28,87,260,144,434,608,1595,2232,377,9424,2639,550,4959,31,30,279,836,155,154,464,216,650,341,2015,13299,7656,899] [5104,15314,11231] b94_r0x b94_r1x
private theorem found94 : ∃ m, A225399 m = 94 := by
  apply certify 94 19418399 5 [(1021,1),(31,1),(29,1),(19,1),(13,1),(11,1),(7,1),(5,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime1021,prime31,prime29,prime19,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b94_r (by decide +kernel)

private theorem b95_r0x0x0x0x0x : hits 821744000 1 [(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384] := by decide +kernel
private theorem b95_r0x0x0x0x1x : hits 821744000 13 [(11,1),(7,1),(5,3),(3,3)] = [13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000] := by decide +kernel
private theorem b95_r0x0x0x0x : hits 821744000 1 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000] := pairHits 821744000 1 13 [(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384] [13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000] b95_r0x0x0x0x0x b95_r0x0x0x0x1x
private theorem b95_r0x0x0x1x0x : hits 821744000 23 [(11,1),(7,1),(5,3),(3,3)] = [23,22,69,207,620,115,575,160,1449,805,252] := by decide +kernel
private theorem b95_r0x0x0x1x1x : hits 821744000 299 [(11,1),(7,1),(5,3),(3,3)] = [299,896] := by decide +kernel
private theorem b95_r0x0x0x1x : hits 821744000 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [23,22,69,207,620,115,575,160,1449,805,252,299,896] := pairHits 821744000 23 13 [(11,1),(7,1),(5,3),(3,3)] [23,22,69,207,620,115,575,160,1449,805,252] [299,896] b95_r0x0x0x1x0x b95_r0x0x0x1x1x
private theorem b95_r0x0x0x : hits 821744000 1 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896] := pairHits 821744000 1 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000] [23,22,69,207,620,115,575,160,1449,805,252,299,896] b95_r0x0x0x0x b95_r0x0x0x1x
private theorem b95_r0x0x1x0x0x : hits 821744000 29 [(11,1),(7,1),(5,3),(3,3)] = [29,28,87,260,144,434,319,4784,2232] := by decide +kernel
private theorem b95_r0x0x1x0x1x : hits 821744000 377 [(11,1),(7,1),(5,3),(3,3)] = [377,2639] := by decide +kernel
private theorem b95_r0x0x1x0x : hits 821744000 29 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [29,28,87,260,144,434,319,4784,2232,377,2639] := pairHits 821744000 29 13 [(11,1),(7,1),(5,3),(3,3)] [29,28,87,260,144,434,319,4784,2232] [377,2639] b95_r0x0x1x0x0x b95_r0x0x1x0x1x
private theorem b95_r0x0x1x1x0x : hits 821744000 667 [(11,1),(7,1),(5,3),(3,3)] = [2001,2000] := by decide +kernel
private theorem b95_r0x0x1x1x1x : hits 821744000 8671 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r0x0x1x1x : hits 821744000 667 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [2001,2000] := pairHits 821744000 667 13 [(11,1),(7,1),(5,3),(3,3)] [2001,2000] [] b95_r0x0x1x1x0x b95_r0x0x1x1x1x
private theorem b95_r0x0x1x : hits 821744000 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000] := pairHits 821744000 29 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [29,28,87,260,144,434,319,4784,2232,377,2639] [2001,2000] b95_r0x0x1x0x b95_r0x0x1x1x
private theorem b95_r0x0x : hits 821744000 1 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896,29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000] := pairHits 821744000 1 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896] [29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000] b95_r0x0x0x b95_r0x0x1x
private theorem b95_r0x1x0x0x0x : hits 821744000 31 [(11,1),(7,1),(5,3),(3,3)] = [31,30,92,279,155,154,464,4185,216,650] := by decide +kernel
private theorem b95_r0x1x0x0x1x : hits 821744000 403 [(11,1),(7,1),(5,3),(3,3)] = [2015] := by decide +kernel
private theorem b95_r0x1x0x0x : hits 821744000 31 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [31,30,92,279,155,154,464,4185,216,650,2015] := pairHits 821744000 31 13 [(11,1),(7,1),(5,3),(3,3)] [31,30,92,279,155,154,464,4185,216,650] [2015] b95_r0x1x0x0x0x b95_r0x1x0x0x1x
private theorem b95_r0x1x0x1x0x : hits 821744000 713 [(11,1),(7,1),(5,3),(3,3)] = [19250,4991] := by decide +kernel
private theorem b95_r0x1x0x1x1x : hits 821744000 9269 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r0x1x0x1x : hits 821744000 713 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [19250,4991] := pairHits 821744000 713 13 [(11,1),(7,1),(5,3),(3,3)] [19250,4991] [] b95_r0x1x0x1x0x b95_r0x1x0x1x1x
private theorem b95_r0x1x0x : hits 821744000 31 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [31,30,92,279,155,154,464,4185,216,650,2015,19250,4991] := pairHits 821744000 31 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [31,30,92,279,155,154,464,4185,216,650,2015] [19250,4991] b95_r0x1x0x0x b95_r0x1x0x1x
private theorem b95_r0x1x1x0x0x : hits 821744000 899 [(11,1),(7,1),(5,3),(3,3)] = [899] := by decide +kernel
private theorem b95_r0x1x1x0x1x : hits 821744000 11687 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r0x1x1x0x : hits 821744000 899 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [899] := pairHits 821744000 899 13 [(11,1),(7,1),(5,3),(3,3)] [899] [] b95_r0x1x1x0x0x b95_r0x1x1x0x1x
private theorem b95_r0x1x1x1x0x : hits 821744000 20677 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r0x1x1x1x1x : hits 821744000 268801 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r0x1x1x1x : hits 821744000 20677 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 20677 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r0x1x1x1x0x b95_r0x1x1x1x1x
private theorem b95_r0x1x1x : hits 821744000 899 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [899] := pairHits 821744000 899 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [899] [] b95_r0x1x1x0x b95_r0x1x1x1x
private theorem b95_r0x1x : hits 821744000 31 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [31,30,92,279,155,154,464,4185,216,650,2015,19250,4991,899] := pairHits 821744000 31 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [31,30,92,279,155,154,464,4185,216,650,2015,19250,4991] [899] b95_r0x1x0x b95_r0x1x1x
private theorem b95_r0x : hits 821744000 1 [(31,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896,29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000,31,30,92,279,155,154,464,4185,216,650,2015,19250,4991,899] := pairHits 821744000 1 31 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896,29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000] [31,30,92,279,155,154,464,4185,216,650,2015,19250,4991,899] b95_r0x0x b95_r0x1x
private theorem b95_r1x0x0x0x0x : hits 821744000 75521 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x0x0x1x : hits 821744000 981773 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x0x0x : hits 821744000 75521 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 75521 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x0x0x0x b95_r1x0x0x0x1x
private theorem b95_r1x0x0x1x0x : hits 821744000 1736983 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x0x1x1x : hits 821744000 22580779 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x0x1x : hits 821744000 1736983 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 1736983 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x0x1x0x b95_r1x0x0x1x1x
private theorem b95_r1x0x0x : hits 821744000 75521 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 75521 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x0x0x b95_r1x0x0x1x
private theorem b95_r1x0x1x0x0x : hits 821744000 2190109 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x1x0x1x : hits 821744000 28471417 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x1x0x : hits 821744000 2190109 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 2190109 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x1x0x0x b95_r1x0x1x0x1x
private theorem b95_r1x0x1x1x0x : hits 821744000 50372507 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x1x1x1x : hits 821744000 654842591 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x0x1x1x : hits 821744000 50372507 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 50372507 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x1x1x0x b95_r1x0x1x1x1x
private theorem b95_r1x0x1x : hits 821744000 2190109 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 2190109 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x1x0x b95_r1x0x1x1x
private theorem b95_r1x0x : hits 821744000 75521 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 75521 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x0x b95_r1x0x1x
private theorem b95_r1x1x0x0x0x : hits 821744000 2341151 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x0x0x1x : hits 821744000 30434963 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x0x0x : hits 821744000 2341151 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 2341151 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x0x0x0x b95_r1x1x0x0x1x
private theorem b95_r1x1x0x1x0x : hits 821744000 53846473 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x0x1x1x : hits 821744000 700004149 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x0x1x : hits 821744000 53846473 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 53846473 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x0x1x0x b95_r1x1x0x1x1x
private theorem b95_r1x1x0x : hits 821744000 2341151 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 2341151 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x0x0x b95_r1x1x0x1x
private theorem b95_r1x1x1x0x0x : hits 821744000 67893379 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x1x0x1x : hits 821744000 882613927 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x1x0x : hits 821744000 67893379 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 67893379 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x1x0x0x b95_r1x1x1x0x1x
private theorem b95_r1x1x1x1x0x : hits 821744000 1561547717 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x1x1x1x : hits 821744000 20300120321 [(11,1),(7,1),(5,3),(3,3)] = [] := by decide +kernel
private theorem b95_r1x1x1x1x : hits 821744000 1561547717 [(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 1561547717 13 [(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x1x1x0x b95_r1x1x1x1x1x
private theorem b95_r1x1x1x : hits 821744000 67893379 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 67893379 23 [(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x1x0x b95_r1x1x1x1x
private theorem b95_r1x1x : hits 821744000 2341151 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 2341151 29 [(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x1x0x b95_r1x1x1x
private theorem b95_r1x : hits 821744000 75521 [(31,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [] := pairHits 821744000 75521 31 [(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [] [] b95_r1x0x b95_r1x1x
private theorem b95_r : hits 821744000 1 [(75521,1),(31,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] = [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896,29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000,31,30,92,279,155,154,464,4185,216,650,2015,19250,4991,899] := pairHits 821744000 1 75521 [(31,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)] [3,2,9,8,27,26,5,4,15,14,45,44,25,24,224,125,124,7,6,21,20,63,62,35,104,175,174,11,10,32,99,55,54,495,275,77,231,230,2079,384,13,12,39,116,351,350,65,64,1624,91,90,1364,143,1287,1000,23,22,69,207,620,115,575,160,1449,805,252,299,896,29,28,87,260,144,434,319,4784,2232,377,2639,2001,2000,31,30,92,279,155,154,464,4185,216,650,2015,19250,4991,899] [] b95_r0x b95_r1x
private theorem found95 : ∃ m, A225399 m = 95 := by
  apply certify 95 821744000 7 [(75521,1),(31,1),(29,1),(23,1),(13,1),(11,1),(7,1),(5,3),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime75521,prime31,prime29,prime23,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b95_r (by decide +kernel)

private theorem b96_r0x0x0x0x : hits 11851839 1 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714] := by decide +kernel
private theorem b96_r0x0x0x1x : hits 11851839 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [17,16,51,153,152,84,119,594,560,935,3926,221,220,2430] := by decide +kernel
private theorem b96_r0x0x0x : hits 11851839 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430] := pairHits 11851839 1 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714] [17,16,51,153,152,84,119,594,560,935,3926,221,220,2430] b96_r0x0x0x0x b96_r0x0x0x1x
private theorem b96_r0x0x1x0x : hits 11851839 19 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717] := by decide +kernel
private theorem b96_r0x0x1x1x : hits 11851839 323 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [323,3552] := by decide +kernel
private theorem b96_r0x0x1x : hits 11851839 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552] := pairHits 11851839 19 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717] [323,3552] b96_r0x0x1x0x b96_r0x0x1x1x
private theorem b96_r0x0x : hits 11851839 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430,19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552] := pairHits 11851839 1 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430] [19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552] b96_r0x0x0x b96_r0x0x1x
private theorem b96_r0x1x0x0x : hits 11851839 37 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [37,36,111,110,259,1295,407,480,3366] := by decide +kernel
private theorem b96_r0x1x0x1x : hits 11851839 629 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [629] := by decide +kernel
private theorem b96_r0x1x0x : hits 11851839 37 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [37,36,111,110,259,1295,407,480,3366,629] := pairHits 11851839 37 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [37,36,111,110,259,1295,407,480,3366] [629] b96_r0x1x0x0x b96_r0x1x0x1x
private theorem b96_r0x1x1x0x : hits 11851839 703 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [703,702] := by decide +kernel
private theorem b96_r0x1x1x1x : hits 11851839 11951 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r0x1x1x : hits 11851839 703 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [703,702] := pairHits 11851839 703 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [703,702] [] b96_r0x1x1x0x b96_r0x1x1x1x
private theorem b96_r0x1x : hits 11851839 37 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [37,36,111,110,259,1295,407,480,3366,629,703,702] := pairHits 11851839 37 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [37,36,111,110,259,1295,407,480,3366,629] [703,702] b96_r0x1x0x b96_r0x1x1x
private theorem b96_r0x : hits 11851839 1 [(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430,19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552,37,36,111,110,259,1295,407,480,3366,629,703,702] := pairHits 11851839 1 37 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430,19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552] [37,36,111,110,259,1295,407,480,3366,629,703,702] b96_r0x0x b96_r0x1x
private theorem b96_r1x0x0x0x : hits 11851839 151 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [151,1359,755,1056,11627] := by decide +kernel
private theorem b96_r1x0x0x1x : hits 11851839 2567 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r1x0x0x : hits 11851839 151 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [151,1359,755,1056,11627] := pairHits 11851839 151 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [151,1359,755,1056,11627] [] b96_r1x0x0x0x b96_r1x0x0x1x
private theorem b96_r1x0x1x0x : hits 11851839 2869 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [37296] := by decide +kernel
private theorem b96_r1x0x1x1x : hits 11851839 48773 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r1x0x1x : hits 11851839 2869 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [37296] := pairHits 11851839 2869 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [37296] [] b96_r1x0x1x0x b96_r1x0x1x1x
private theorem b96_r1x0x : hits 11851839 151 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [151,1359,755,1056,11627,37296] := pairHits 11851839 151 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [151,1359,755,1056,11627] [37296] b96_r1x0x0x b96_r1x0x1x
private theorem b96_r1x1x0x0x : hits 11851839 5587 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r1x1x0x1x : hits 11851839 94979 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r1x1x0x : hits 11851839 5587 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := pairHits 11851839 5587 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [] [] b96_r1x1x0x0x b96_r1x1x0x1x
private theorem b96_r1x1x1x0x : hits 11851839 106153 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r1x1x1x1x : hits 11851839 1804601 [(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := by decide +kernel
private theorem b96_r1x1x1x : hits 11851839 106153 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := pairHits 11851839 106153 17 [(13,1),(11,1),(7,1),(5,1),(3,5)] [] [] b96_r1x1x1x0x b96_r1x1x1x1x
private theorem b96_r1x1x : hits 11851839 5587 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [] := pairHits 11851839 5587 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [] [] b96_r1x1x0x b96_r1x1x1x
private theorem b96_r1x : hits 11851839 151 [(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [151,1359,755,1056,11627,37296] := pairHits 11851839 151 37 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [151,1359,755,1056,11627,37296] [] b96_r1x0x b96_r1x1x
private theorem b96_r : hits 11851839 1 [(151,1),(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430,19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552,37,36,111,110,259,1295,407,480,3366,629,703,702,151,1359,755,1056,11627,37296] := pairHits 11851839 1 151 [(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)] [3,2,9,8,27,26,80,5,4,15,14,44,135,1215,7,6,21,20,63,189,35,34,104,11,10,33,32,296,55,54,494,77,76,2079,13,12,39,38,351,65,64,90,272,455,143,714,17,16,51,153,152,84,119,594,560,935,3926,221,220,2430,19,18,56,170,1539,95,285,7695,132,665,5984,209,208,740,1728,2717,323,3552,37,36,111,110,259,1295,407,480,3366,629,703,702] [151,1359,755,1056,11627,37296] b96_r0x b96_r1x
private theorem found96 : ∃ m, A225399 m = 96 := by
  apply certify 96 11851839 6 [(151,1),(37,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,5)]
  · simp only [List.all_cons,List.all_nil,prime151,prime37,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b96_r (by decide +kernel)

private theorem b97_r0x0x0x0x : hits 13196722175 1 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714] := by decide +kernel
private theorem b97_r0x0x0x1x : hits 13196722175 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431] := by decide +kernel
private theorem b97_r0x0x0x : hits 13196722175 1 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431] := pairHits 13196722175 1 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714] [17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431] b97_r0x0x0x0x b97_r0x0x0x1x
private theorem b97_r0x0x1x0x : hits 13196722175 19 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728] := by decide +kernel
private theorem b97_r0x0x1x1x : hits 13196722175 323 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [323,2260,4199] := by decide +kernel
private theorem b97_r0x0x1x : hits 13196722175 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199] := pairHits 13196722175 19 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728] [323,2260,4199] b97_r0x0x1x0x b97_r0x0x1x1x
private theorem b97_r0x0x : hits 13196722175 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431,19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199] := pairHits 13196722175 1 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431] [19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199] b97_r0x0x0x b97_r0x0x1x
private theorem b97_r0x1x0x0x : hits 13196722175 113 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [113,112,339,9152,791,7344] := by decide +kernel
private theorem b97_r0x1x0x1x : hits 13196722175 1921 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [1920,17289] := by decide +kernel
private theorem b97_r0x1x0x : hits 13196722175 113 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [113,112,339,9152,791,7344,1920,17289] := pairHits 13196722175 113 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [113,112,339,9152,791,7344] [1920,17289] b97_r0x1x0x0x b97_r0x1x0x1x
private theorem b97_r0x1x1x0x : hits 13196722175 2147 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r0x1x1x1x : hits 13196722175 36499 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r0x1x1x : hits 13196722175 2147 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 2147 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r0x1x1x0x b97_r0x1x1x1x
private theorem b97_r0x1x : hits 13196722175 113 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [113,112,339,9152,791,7344,1920,17289] := pairHits 13196722175 113 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [113,112,339,9152,791,7344,1920,17289] [] b97_r0x1x0x b97_r0x1x1x
private theorem b97_r0x : hits 13196722175 1 [(113,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431,19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199,113,112,339,9152,791,7344,1920,17289] := pairHits 13196722175 1 113 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431,19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199] [113,112,339,9152,791,7344,1920,17289] b97_r0x0x b97_r0x1x
private theorem b97_r1x0x0x0x : hits 13196722175 17959 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x0x0x1x : hits 13196722175 305303 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x0x0x : hits 13196722175 17959 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 17959 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x0x0x0x b97_r1x0x0x1x
private theorem b97_r1x0x1x0x : hits 13196722175 341221 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x0x1x1x : hits 13196722175 5800757 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x0x1x : hits 13196722175 341221 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 341221 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x0x1x0x b97_r1x0x1x1x
private theorem b97_r1x0x : hits 13196722175 17959 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 17959 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x0x0x b97_r1x0x1x
private theorem b97_r1x1x0x0x : hits 13196722175 2029367 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x1x0x1x : hits 13196722175 34499239 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x1x0x : hits 13196722175 2029367 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 2029367 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x1x0x0x b97_r1x1x0x1x
private theorem b97_r1x1x1x0x : hits 13196722175 38557973 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x1x1x1x : hits 13196722175 655485541 [(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := by decide +kernel
private theorem b97_r1x1x1x : hits 13196722175 38557973 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 38557973 17 [(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x1x1x0x b97_r1x1x1x1x
private theorem b97_r1x1x : hits 13196722175 2029367 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 2029367 19 [(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x1x0x b97_r1x1x1x
private theorem b97_r1x : hits 13196722175 17959 [(113,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [] := pairHits 13196722175 17959 113 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [] [] b97_r1x0x b97_r1x1x
private theorem b97_r : hits 13196722175 1 [(17959,1),(113,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] = [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431,19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199,113,112,339,9152,791,7344,1920,17289] := pairHits 13196722175 1 17959 [(113,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)] [3,2,9,8,27,26,80,5,4,15,14,44,135,25,24,75,225,224,7,6,21,20,63,189,35,34,104,175,11,10,33,32,99,55,54,494,77,76,2079,384,13,12,39,38,351,350,65,64,324,2925,90,272,455,4095,143,714,17,16,51,50,153,152,84,255,119,594,560,935,220,9944,2431,19,18,56,170,512,1539,95,285,475,132,399,5984,209,208,1728,323,2260,4199,113,112,339,9152,791,7344,1920,17289] [] b97_r0x b97_r1x
private theorem found97 : ∃ m, A225399 m = 97 := by
  apply certify 97 13196722175 17 [(17959,1),(113,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,2),(3,4)]
  · simp only [List.all_cons,List.all_nil,prime17959,prime113,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b97_r (by decide +kernel)

private theorem b98_r0x0x0x0x : hits 46805759 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431] := by decide +kernel
private theorem b98_r0x0x0x1x : hits 46805759 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [19,18,56,170,95,285,855,132,1196,5984,209,208,322] := by decide +kernel
private theorem b98_r0x0x0x : hits 46805759 1 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322] := pairHits 46805759 1 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431] [19,18,56,170,95,285,855,132,1196,5984,209,208,322] b98_r0x0x0x0x b98_r0x0x0x1x
private theorem b98_r0x0x1x0x : hits 46805759 23 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301] := by decide +kernel
private theorem b98_r0x0x1x1x : hits 46805759 437 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [2184,3059,15295] := by decide +kernel
private theorem b98_r0x0x1x : hits 46805759 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295] := pairHits 46805759 23 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301] [2184,3059,15295] b98_r0x0x1x0x b98_r0x0x1x1x
private theorem b98_r0x0x : hits 46805759 1 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295] := pairHits 46805759 1 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322] [23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295] b98_r0x0x0x b98_r0x0x1x
private theorem b98_r0x1x0x0x : hits 46805759 107 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [321,320,748,3744,1819] := by decide +kernel
private theorem b98_r0x1x0x1x : hits 46805759 2033 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [10165] := by decide +kernel
private theorem b98_r0x1x0x : hits 46805759 107 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [321,320,748,3744,1819,10165] := pairHits 46805759 107 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [321,320,748,3744,1819] [10165] b98_r0x1x0x0x b98_r0x1x0x1x
private theorem b98_r0x1x1x0x : hits 46805759 2461 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [51680] := by decide +kernel
private theorem b98_r0x1x1x1x : hits 46805759 46759 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r0x1x1x : hits 46805759 2461 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [51680] := pairHits 46805759 2461 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [51680] [] b98_r0x1x1x0x b98_r0x1x1x1x
private theorem b98_r0x1x : hits 46805759 107 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [321,320,748,3744,1819,10165,51680] := pairHits 46805759 107 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [321,320,748,3744,1819,10165] [51680] b98_r0x1x0x b98_r0x1x1x
private theorem b98_r0x : hits 46805759 1 [(107,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295,321,320,748,3744,1819,10165,51680] := pairHits 46805759 1 107 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295] [321,320,748,3744,1819,10165,51680] b98_r0x0x b98_r0x1x
private theorem b98_r1x0x0x0x : hits 46805759 239 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [239,238,1195,1672] := by decide +kernel
private theorem b98_r1x0x0x1x : hits 46805759 4541 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x0x0x : hits 46805759 239 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [239,238,1195,1672] := pairHits 46805759 239 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [239,238,1195,1672] [] b98_r1x0x0x0x b98_r1x0x0x1x
private theorem b98_r1x0x1x0x : hits 46805759 5497 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x0x1x1x : hits 46805759 104443 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x0x1x : hits 46805759 5497 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 46805759 5497 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b98_r1x0x1x0x b98_r1x0x1x1x
private theorem b98_r1x0x : hits 46805759 239 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [239,238,1195,1672] := pairHits 46805759 239 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [239,238,1195,1672] [] b98_r1x0x0x b98_r1x0x1x
private theorem b98_r1x1x0x0x : hits 46805759 25573 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x1x0x1x : hits 46805759 485887 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x1x0x : hits 46805759 25573 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 46805759 25573 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b98_r1x1x0x0x b98_r1x1x0x1x
private theorem b98_r1x1x1x0x : hits 46805759 588179 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x1x1x1x : hits 46805759 11175401 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := by decide +kernel
private theorem b98_r1x1x1x : hits 46805759 588179 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 46805759 588179 19 [(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b98_r1x1x1x0x b98_r1x1x1x1x
private theorem b98_r1x1x : hits 46805759 25573 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [] := pairHits 46805759 25573 23 [(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [] [] b98_r1x1x0x b98_r1x1x1x
private theorem b98_r1x : hits 46805759 239 [(107,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [239,238,1195,1672] := pairHits 46805759 239 107 [(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [239,238,1195,1672] [] b98_r1x0x b98_r1x1x
private theorem b98_r : hits 46805759 1 [(239,1),(107,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] = [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295,321,320,748,3744,1819,10165,51680,239,238,1195,1672] := pairHits 46805759 1 239 [(107,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)] [3,2,9,8,5,4,15,14,45,44,7,6,21,20,63,35,34,104,11,10,33,32,55,494,77,76,230,384,13,12,39,38,65,64,91,90,272,455,143,428,1287,714,17,16,51,153,152,84,255,119,1070,560,935,220,1104,2431,19,18,56,170,95,285,855,132,1196,5984,209,208,322,23,22,69,68,207,114,160,252,759,896,1495,390,3519,2736,4301,2184,3059,15295,321,320,748,3744,1819,10165,51680] [239,238,1195,1672] b98_r0x b98_r1x
private theorem found98 : ∃ m, A225399 m = 98 := by
  apply certify 98 46805759 8 [(239,1),(107,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,1),(5,1),(3,2)]
  · simp only [List.all_cons,List.all_nil,prime239,prime107,prime23,prime19,prime17,prime13,prime11,prime7,prime5,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b98_r (by decide +kernel)

private theorem b99_r0x0x0x0x0x : hits 3594612735 1 [(7,1),(5,1),(19,2),(3,5)] = [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635] := by decide +kernel
private theorem b99_r0x0x0x0x1x : hits 3594612735 11 [(7,1),(5,1),(19,2),(3,5)] = [11,10,33,32,209,208,55,54,494,77,76,2079,1462,384] := by decide +kernel
private theorem b99_r0x0x0x0x : hits 3594612735 1 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384] := pairHits 3594612735 1 11 [(7,1),(5,1),(19,2),(3,5)] [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635] [11,10,33,32,209,208,55,54,494,77,76,2079,1462,384] b99_r0x0x0x0x0x b99_r0x0x0x0x1x
private theorem b99_r0x0x0x1x0x : hits 3594612735 13 [(7,1),(5,1),(19,2),(3,5)] = [13,12,39,38,351,14079,65,64,90,272,1728,455,4095] := by decide +kernel
private theorem b99_r0x0x0x1x1x : hits 3594612735 143 [(7,1),(5,1),(19,2),(3,5)] = [143,429,714] := by decide +kernel
private theorem b99_r0x0x0x1x : hits 3594612735 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714] := pairHits 3594612735 13 11 [(7,1),(5,1),(19,2),(3,5)] [13,12,39,38,351,14079,65,64,90,272,1728,455,4095] [143,429,714] b99_r0x0x0x1x0x b99_r0x0x0x1x1x
private theorem b99_r0x0x0x : hits 3594612735 1 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714] := pairHits 3594612735 1 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384] [13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714] b99_r0x0x0x0x b99_r0x0x0x1x
private theorem b99_r0x0x1x0x0x : hits 3594612735 17 [(7,1),(5,1),(19,2),(3,5)] = [17,16,51,153,152,1376,323,85,84,255,119,594] := by decide +kernel
private theorem b99_r0x0x1x0x1x : hits 3594612735 187 [(7,1),(5,1),(19,2),(3,5)] = [560,935] := by decide +kernel
private theorem b99_r0x0x1x0x : hits 3594612735 17 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [17,16,51,153,152,1376,323,85,84,255,119,594,560,935] := pairHits 3594612735 17 11 [(7,1),(5,1),(19,2),(3,5)] [17,16,51,153,152,1376,323,85,84,255,119,594] [560,935] b99_r0x0x1x0x0x b99_r0x0x1x0x1x
private theorem b99_r0x0x1x1x0x : hits 3594612735 221 [(7,1),(5,1),(19,2),(3,5)] = [220,1547] := by decide +kernel
private theorem b99_r0x0x1x1x1x : hits 3594612735 2431 [(7,1),(5,1),(19,2),(3,5)] = [2431,2430] := by decide +kernel
private theorem b99_r0x0x1x1x : hits 3594612735 221 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [220,1547,2431,2430] := pairHits 3594612735 221 11 [(7,1),(5,1),(19,2),(3,5)] [220,1547] [2431,2430] b99_r0x0x1x1x0x b99_r0x0x1x1x1x
private theorem b99_r0x0x1x : hits 3594612735 17 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430] := pairHits 3594612735 17 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [17,16,51,153,152,1376,323,85,84,255,119,594,560,935] [220,1547,2431,2430] b99_r0x0x1x0x b99_r0x0x1x1x
private theorem b99_r0x0x : hits 3594612735 1 [(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714,17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430] := pairHits 3594612735 1 17 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714] [17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430] b99_r0x0x0x b99_r0x0x1x
private theorem b99_r0x1x0x0x0x : hits 3594612735 43 [(7,1),(5,1),(19,2),(3,5)] = [43,42,129,128,816,215,645,5719] := by decide +kernel
private theorem b99_r0x1x0x0x1x : hits 3594612735 473 [(7,1),(5,1),(19,2),(3,5)] = [4256] := by decide +kernel
private theorem b99_r0x1x0x0x : hits 3594612735 43 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [43,42,129,128,816,215,645,5719,4256] := pairHits 3594612735 43 11 [(7,1),(5,1),(19,2),(3,5)] [43,42,129,128,816,215,645,5719] [4256] b99_r0x1x0x0x0x b99_r0x1x0x0x1x
private theorem b99_r0x1x0x1x0x : hits 3594612735 559 [(7,1),(5,1),(19,2),(3,5)] = [559] := by decide +kernel
private theorem b99_r0x1x0x1x1x : hits 3594612735 6149 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r0x1x0x1x : hits 3594612735 559 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [559] := pairHits 3594612735 559 11 [(7,1),(5,1),(19,2),(3,5)] [559] [] b99_r0x1x0x1x0x b99_r0x1x0x1x1x
private theorem b99_r0x1x0x : hits 3594612735 43 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [43,42,129,128,816,215,645,5719,4256,559] := pairHits 3594612735 43 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [43,42,129,128,816,215,645,5719,4256] [559] b99_r0x1x0x0x b99_r0x1x0x1x
private theorem b99_r0x1x1x0x0x : hits 3594612735 731 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r0x1x1x0x1x : hits 3594612735 8041 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r0x1x1x0x : hits 3594612735 731 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 731 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r0x1x1x0x0x b99_r0x1x1x0x1x
private theorem b99_r0x1x1x1x0x : hits 3594612735 9503 [(7,1),(5,1),(19,2),(3,5)] = [9503] := by decide +kernel
private theorem b99_r0x1x1x1x1x : hits 3594612735 104533 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r0x1x1x1x : hits 3594612735 9503 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [9503] := pairHits 3594612735 9503 11 [(7,1),(5,1),(19,2),(3,5)] [9503] [] b99_r0x1x1x1x0x b99_r0x1x1x1x1x
private theorem b99_r0x1x1x : hits 3594612735 731 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [9503] := pairHits 3594612735 731 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [] [9503] b99_r0x1x1x0x b99_r0x1x1x1x
private theorem b99_r0x1x : hits 3594612735 43 [(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [43,42,129,128,816,215,645,5719,4256,559,9503] := pairHits 3594612735 43 17 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [43,42,129,128,816,215,645,5719,4256,559] [9503] b99_r0x1x0x b99_r0x1x1x
private theorem b99_r0x : hits 3594612735 1 [(43,1),(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714,17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430,43,42,129,128,816,215,645,5719,4256,559,9503] := pairHits 3594612735 1 43 [(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714,17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430] [43,42,129,128,816,215,645,5719,4256,559,9503] b99_r0x0x b99_r0x1x
private theorem b99_r1x0x0x0x0x : hits 3594612735 9829 [(7,1),(5,1),(19,2),(3,5)] = [9828] := by decide +kernel
private theorem b99_r1x0x0x0x1x : hits 3594612735 108119 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x0x0x : hits 3594612735 9829 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [9828] := pairHits 3594612735 9829 11 [(7,1),(5,1),(19,2),(3,5)] [9828] [] b99_r1x0x0x0x0x b99_r1x0x0x0x1x
private theorem b99_r1x0x0x1x0x : hits 3594612735 127777 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x0x1x1x : hits 3594612735 1405547 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x0x1x : hits 3594612735 127777 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 127777 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x0x0x1x0x b99_r1x0x0x1x1x
private theorem b99_r1x0x0x : hits 3594612735 9829 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [9828] := pairHits 3594612735 9829 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [9828] [] b99_r1x0x0x0x b99_r1x0x0x1x
private theorem b99_r1x0x1x0x0x : hits 3594612735 167093 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x1x0x1x : hits 3594612735 1838023 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x1x0x : hits 3594612735 167093 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 167093 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x0x1x0x0x b99_r1x0x1x0x1x
private theorem b99_r1x0x1x1x0x : hits 3594612735 2172209 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x1x1x1x : hits 3594612735 23894299 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x0x1x1x : hits 3594612735 2172209 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 2172209 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x0x1x1x0x b99_r1x0x1x1x1x
private theorem b99_r1x0x1x : hits 3594612735 167093 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 167093 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x0x1x0x b99_r1x0x1x1x
private theorem b99_r1x0x : hits 3594612735 9829 [(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [9828] := pairHits 3594612735 9829 17 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [9828] [] b99_r1x0x0x b99_r1x0x1x
private theorem b99_r1x1x0x0x0x : hits 3594612735 422647 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x0x0x1x : hits 3594612735 4649117 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x0x0x : hits 3594612735 422647 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 422647 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x0x0x0x b99_r1x1x0x0x1x
private theorem b99_r1x1x0x1x0x : hits 3594612735 5494411 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x0x1x1x : hits 3594612735 60438521 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x0x1x : hits 3594612735 5494411 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 5494411 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x0x1x0x b99_r1x1x0x1x1x
private theorem b99_r1x1x0x : hits 3594612735 422647 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 422647 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x0x0x b99_r1x1x0x1x
private theorem b99_r1x1x1x0x0x : hits 3594612735 7184999 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x1x0x1x : hits 3594612735 79034989 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x1x0x : hits 3594612735 7184999 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 7184999 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x1x0x0x b99_r1x1x1x0x1x
private theorem b99_r1x1x1x1x0x : hits 3594612735 93404987 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x1x1x1x : hits 3594612735 1027454857 [(7,1),(5,1),(19,2),(3,5)] = [] := by decide +kernel
private theorem b99_r1x1x1x1x : hits 3594612735 93404987 [(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 93404987 11 [(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x1x1x0x b99_r1x1x1x1x1x
private theorem b99_r1x1x1x : hits 3594612735 7184999 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 7184999 13 [(11,1),(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x1x0x b99_r1x1x1x1x
private theorem b99_r1x1x : hits 3594612735 422647 [(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [] := pairHits 3594612735 422647 17 [(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [] [] b99_r1x1x0x b99_r1x1x1x
private theorem b99_r1x : hits 3594612735 9829 [(43,1),(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [9828] := pairHits 3594612735 9829 43 [(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [9828] [] b99_r1x0x b99_r1x1x
private theorem b99_r : hits 3594612735 1 [(9829,1),(43,1),(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] = [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714,17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430,43,42,129,128,816,215,645,5719,4256,559,9503,9828] := pairHits 3594612735 1 9829 [(43,1),(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)] [3,2,9,8,27,26,80,19,18,56,171,170,512,1539,360,29240,5,4,15,14,44,135,1215,95,285,1805,7,6,21,20,63,189,132,35,34,104,945,5984,12635,11,10,33,32,209,208,55,54,494,77,76,2079,1462,384,13,12,39,38,351,14079,65,64,90,272,1728,455,4095,143,429,714,17,16,51,153,152,1376,323,85,84,255,119,594,560,935,220,1547,2431,2430,43,42,129,128,816,215,645,5719,4256,559,9503] [9828] b99_r0x b99_r1x
private theorem found99 : ∃ m, A225399 m = 99 := by
  apply certify 99 3594612735 12 [(9829,1),(43,1),(17,1),(13,1),(11,1),(7,1),(5,1),(19,2),(3,5)]
  · simp only [List.all_cons,List.all_nil,prime9829,prime43,prime17,prime13,prime11,prime7,prime5,prime19,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b99_r (by decide +kernel)

private theorem b100_r0x0x0x0x0x : hits 52510352895 1 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714] := by decide +kernel
private theorem b100_r0x0x0x0x1x : hits 52510352895 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431] := by decide +kernel
private theorem b100_r0x0x0x0x : hits 52510352895 1 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431] := pairHits 52510352895 1 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714] [17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431] b100_r0x0x0x0x0x b100_r0x0x0x0x1x
private theorem b100_r0x0x0x1x0x : hits 52510352895 19 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728] := by decide +kernel
private theorem b100_r0x0x0x1x1x : hits 52510352895 323 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [2261] := by decide +kernel
private theorem b100_r0x0x0x1x : hits 52510352895 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261] := pairHits 52510352895 19 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728] [2261] b100_r0x0x0x1x0x b100_r0x0x0x1x1x
private theorem b100_r0x0x0x : hits 52510352895 1 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261] := pairHits 52510352895 1 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431] [19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261] b100_r0x0x0x0x b100_r0x0x0x1x
private theorem b100_r0x0x1x0x0x : hits 52510352895 29 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [29,28,87,260,783,203,608,144,7105,319,1595,377,2639] := by decide +kernel
private theorem b100_r0x0x1x0x1x : hits 52510352895 493 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [493,2464] := by decide +kernel
private theorem b100_r0x0x1x0x : hits 52510352895 29 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] := pairHits 52510352895 29 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [29,28,87,260,783,203,608,144,7105,319,1595,377,2639] [493,2464] b100_r0x0x1x0x0x b100_r0x0x1x0x1x
private theorem b100_r0x0x1x1x0x : hits 52510352895 551 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x0x1x1x1x : hits 52510352895 9367 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x0x1x1x : hits 52510352895 551 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 551 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x0x1x1x0x b100_r0x0x1x1x1x
private theorem b100_r0x0x1x : hits 52510352895 29 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] := pairHits 52510352895 29 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] [] b100_r0x0x1x0x b100_r0x0x1x1x
private theorem b100_r0x0x : hits 52510352895 1 [(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261,29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] := pairHits 52510352895 1 29 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261] [29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] b100_r0x0x0x b100_r0x0x1x
private theorem b100_r0x1x0x0x0x : hits 52510352895 10949 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x0x0x1x : hits 52510352895 186133 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x0x0x : hits 52510352895 10949 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 10949 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x0x0x0x b100_r0x1x0x0x1x
private theorem b100_r0x1x0x1x0x : hits 52510352895 208031 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x0x1x1x : hits 52510352895 3536527 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x0x1x : hits 52510352895 208031 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 208031 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x0x1x0x b100_r0x1x0x1x1x
private theorem b100_r0x1x0x : hits 52510352895 10949 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 10949 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x0x0x b100_r0x1x0x1x
private theorem b100_r0x1x1x0x0x : hits 52510352895 317521 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x1x0x1x : hits 52510352895 5397857 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x1x0x : hits 52510352895 317521 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 317521 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x1x0x0x b100_r0x1x1x0x1x
private theorem b100_r0x1x1x1x0x : hits 52510352895 6032899 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x1x1x1x : hits 52510352895 102559283 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r0x1x1x1x : hits 52510352895 6032899 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 6032899 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x1x1x0x b100_r0x1x1x1x1x
private theorem b100_r0x1x1x : hits 52510352895 317521 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 317521 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x1x0x b100_r0x1x1x1x
private theorem b100_r0x1x : hits 52510352895 10949 [(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 10949 29 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r0x1x0x b100_r0x1x1x
private theorem b100_r0x : hits 52510352895 1 [(10949,1),(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261,29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] := pairHits 52510352895 1 10949 [(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261,29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] [] b100_r0x0x b100_r0x1x
private theorem b100_r1x0x0x0x0x : hits 52510352895 55511 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x0x0x1x : hits 52510352895 943687 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x0x0x : hits 52510352895 55511 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 55511 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x0x0x0x b100_r1x0x0x0x1x
private theorem b100_r1x0x0x1x0x : hits 52510352895 1054709 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x0x1x1x : hits 52510352895 17930053 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x0x1x : hits 52510352895 1054709 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 1054709 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x0x1x0x b100_r1x0x0x1x1x
private theorem b100_r1x0x0x : hits 52510352895 55511 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 55511 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x0x0x b100_r1x0x0x1x
private theorem b100_r1x0x1x0x0x : hits 52510352895 1609819 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x1x0x1x : hits 52510352895 27366923 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x1x0x : hits 52510352895 1609819 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 1609819 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x1x0x0x b100_r1x0x1x0x1x
private theorem b100_r1x0x1x1x0x : hits 52510352895 30586561 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x1x1x1x : hits 52510352895 519971537 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x0x1x1x : hits 52510352895 30586561 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 30586561 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x1x1x0x b100_r1x0x1x1x1x
private theorem b100_r1x0x1x : hits 52510352895 1609819 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 1609819 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x1x0x b100_r1x0x1x1x
private theorem b100_r1x0x : hits 52510352895 55511 [(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 55511 29 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x0x b100_r1x0x1x
private theorem b100_r1x1x0x0x0x : hits 52510352895 607789939 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x0x0x1x : hits 52510352895 10332428963 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x0x0x : hits 52510352895 607789939 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 607789939 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x0x0x0x b100_r1x1x0x0x1x
private theorem b100_r1x1x0x1x0x : hits 52510352895 11548008841 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x0x1x1x : hits 52510352895 196316150297 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x0x1x : hits 52510352895 11548008841 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 11548008841 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x0x1x0x b100_r1x1x0x1x1x
private theorem b100_r1x1x0x : hits 52510352895 607789939 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 607789939 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x0x0x b100_r1x1x0x1x
private theorem b100_r1x1x1x0x0x : hits 52510352895 17625908231 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x1x0x1x : hits 52510352895 299640439927 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x1x0x : hits 52510352895 17625908231 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 17625908231 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x1x0x0x b100_r1x1x1x0x1x
private theorem b100_r1x1x1x1x0x : hits 52510352895 334892256389 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x1x1x1x : hits 52510352895 5693168358613 [(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := by decide +kernel
private theorem b100_r1x1x1x1x : hits 52510352895 334892256389 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 334892256389 17 [(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x1x1x0x b100_r1x1x1x1x1x
private theorem b100_r1x1x1x : hits 52510352895 17625908231 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 17625908231 19 [(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x1x0x b100_r1x1x1x1x
private theorem b100_r1x1x : hits 52510352895 607789939 [(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 607789939 29 [(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x1x0x b100_r1x1x1x
private theorem b100_r1x : hits 52510352895 55511 [(10949,1),(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [] := pairHits 52510352895 55511 10949 [(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [] [] b100_r1x0x b100_r1x1x
private theorem b100_r : hits 52510352895 1 [(55511,1),(10949,1),(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] = [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261,29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] := pairHits 52510352895 1 55511 [(10949,1),(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)] [3,2,9,8,27,26,7,6,21,20,63,189,48,441,440,5,4,15,14,44,135,35,34,104,2204,11,10,33,32,98,77,76,231,2079,539,55,54,494,384,13,12,39,38,116,351,90,272,637,65,64,195,455,143,714,17,16,51,153,152,119,832,84,255,594,560,935,220,4640,2431,19,18,57,56,170,512,132,95,285,5984,209,208,1044,3135,1728,2261,29,28,87,260,783,203,608,144,7105,319,1595,377,2639,493,2464] [] b100_r0x b100_r1x
private theorem found100 : ∃ m, A225399 m = 100 := by
  apply certify 100 52510352895 9 [(55511,1),(10949,1),(29,1),(19,1),(17,1),(13,1),(11,1),(5,1),(7,2),(3,3)]
  · simp only [List.all_cons,List.all_nil,prime55511,prime10949,prime29,prime19,prime17,prime13,prime11,prime5,prime7,prime3,Bool.and_true]
  · decide +kernel
  · exact checkedCard b100_r (by decide +kernel)
end A225400Certificate

theorem OMA.solution : OMA.R_oeis_a225400_R1.H1 := by
  intro n hn
  interval_cases n
  · exact A225400Certificate.found0
  · exact A225400Certificate.found1
  · exact A225400Certificate.found2
  · exact A225400Certificate.found3
  · exact A225400Certificate.found4
  · exact A225400Certificate.found5
  · exact A225400Certificate.found6
  · exact A225400Certificate.found7
  · exact A225400Certificate.found8
  · exact A225400Certificate.found9
  · exact A225400Certificate.found10
  · exact A225400Certificate.found11
  · exact A225400Certificate.found12
  · exact A225400Certificate.found13
  · exact A225400Certificate.found14
  · exact A225400Certificate.found15
  · exact A225400Certificate.found16
  · exact A225400Certificate.found17
  · exact A225400Certificate.found18
  · exact A225400Certificate.found19
  · exact A225400Certificate.found20
  · exact A225400Certificate.found21
  · exact A225400Certificate.found22
  · exact A225400Certificate.found23
  · exact A225400Certificate.found24
  · exact A225400Certificate.found25
  · exact A225400Certificate.found26
  · exact A225400Certificate.found27
  · exact A225400Certificate.found28
  · exact A225400Certificate.found29
  · exact A225400Certificate.found30
  · exact A225400Certificate.found31
  · exact A225400Certificate.found32
  · exact A225400Certificate.found33
  · exact A225400Certificate.found34
  · exact A225400Certificate.found35
  · exact A225400Certificate.found36
  · exact A225400Certificate.found37
  · exact A225400Certificate.found38
  · exact A225400Certificate.found39
  · exact A225400Certificate.found40
  · exact A225400Certificate.found41
  · exact A225400Certificate.found42
  · exact A225400Certificate.found43
  · exact A225400Certificate.found44
  · exact A225400Certificate.found45
  · exact A225400Certificate.found46
  · exact A225400Certificate.found47
  · exact A225400Certificate.found48
  · exact A225400Certificate.found49
  · exact A225400Certificate.found50
  · exact A225400Certificate.found51
  · exact A225400Certificate.found52
  · exact A225400Certificate.found53
  · exact A225400Certificate.found54
  · exact A225400Certificate.found55
  · exact A225400Certificate.found56
  · exact A225400Certificate.found57
  · exact A225400Certificate.found58
  · exact A225400Certificate.found59
  · exact A225400Certificate.found60
  · exact A225400Certificate.found61
  · exact A225400Certificate.found62
  · exact A225400Certificate.found63
  · exact A225400Certificate.found64
  · exact A225400Certificate.found65
  · exact A225400Certificate.found66
  · exact A225400Certificate.found67
  · exact A225400Certificate.found68
  · exact A225400Certificate.found69
  · exact A225400Certificate.found70
  · exact A225400Certificate.found71
  · exact A225400Certificate.found72
  · exact A225400Certificate.found73
  · exact A225400Certificate.found74
  · exact A225400Certificate.found75
  · exact A225400Certificate.found76
  · exact A225400Certificate.found77
  · exact A225400Certificate.found78
  · exact A225400Certificate.found79
  · exact A225400Certificate.found80
  · exact A225400Certificate.found81
  · exact A225400Certificate.found82
  · exact A225400Certificate.found83
  · exact A225400Certificate.found84
  · exact A225400Certificate.found85
  · exact A225400Certificate.found86
  · exact A225400Certificate.found87
  · exact A225400Certificate.found88
  · exact A225400Certificate.found89
  · exact A225400Certificate.found90
  · exact A225400Certificate.found91
  · exact A225400Certificate.found92
  · exact A225400Certificate.found93
  · exact A225400Certificate.found94
  · exact A225400Certificate.found95
  · exact A225400Certificate.found96
  · exact A225400Certificate.found97
  · exact A225400Certificate.found98
  · exact A225400Certificate.found99
  · exact A225400Certificate.found100
