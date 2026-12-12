import OMAStatements.S_oeis_a236256

/-!
The same prime central-binomial difference supplies witnesses for every index
from 411 through 595. Any witness with parameter m also satisfies n ≤ 34 m²,
so a proof of the tail must use unbounded prime-producing parameters.
-/

namespace OMA.R_oeis_a236256_R1

open OMA.S_oeis_a236256

-- The modular-power and Lucas checks use the construction from A230852.R1.
private def pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let b := pm m a f (e / 2)
      if e % 2 = 1 then (b * b % m) * a % m else b * b % m

private theorem pm_spec (m a : ℕ) : ∀ f e, e < 2 ^ f → pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst e; simp [pm]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h2]
    split_ifs with h0 h1
    · subst e; simp
    · rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega
    · rw [← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega

private theorem cast_pow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private def lucasTest (p a : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 132 * 2 ^ 132) && (pm p a 264 (p - 1) == 1) &&
    ((xs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    xs.all (fun x => pm p a 264 ((p - 1) / x.1) != 1)

private theorem lucas_sound {p a : ℕ} {xs : List (ℕ × ℕ)} (h : lucasTest p a xs = true)
    (hprime : ∀ x ∈ xs, x.1.Prime) : p.Prime := by
  simp only [lucasTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp, hpbound⟩, ha⟩, hprod⟩, hall⟩ := h
  have hb : p < 2 ^ 264 := by simpa only [← pow_add] using hpbound
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one hp, ← pm_spec p a 264 _ ((Nat.sub_le p 1).trans_lt hb)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨_, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have he := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst q
    have he : (p - 1) / x.1 < 2 ^ 264 :=
      (Nat.div_le_self _ _).trans_lt ((Nat.sub_le p 1).trans_lt hb)
    rw [ne_eq, cast_pow_eq_one hp, ← pm_spec p a 264 _ he]
    exact hall x hx

set_option maxRecDepth 20000 in
private theorem prime_677 : Nat.Prime 677 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (13, 2)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_5417 : Nat.Prime 5417 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (677, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · exact prime_677

set_option maxRecDepth 20000 in
private theorem prime_137 : Nat.Prime 137 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (17, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_56993 : Nat.Prime 56993 := by
  apply lucas_sound (a := 3) (xs := [(2, 5), (13, 1), (137, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_137

set_option maxRecDepth 20000 in
private theorem prime_1139861 : Nat.Prime 1139861 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (5, 1), (56993, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_56993

set_option maxRecDepth 20000 in
private theorem prime_443 : Nat.Prime 443 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (13, 1), (17, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_2659 : Nat.Prime 2659 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (3, 1), (443, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_443

set_option maxRecDepth 20000 in
private theorem prime_632843 : Nat.Prime 632843 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (7, 1), (17, 1), (2659, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_2659

set_option maxRecDepth 20000 in
private theorem prime_102520567 : Nat.Prime 102520567 := by
  apply lucas_sound (a := 3) (xs := [(2, 1), (3, 4), (632843, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_632843

set_option maxRecDepth 20000 in
private theorem prime_79 : Nat.Prime 79 := by
  apply lucas_sound (a := 3) (xs := [(2, 1), (3, 1), (13, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_281 : Nat.Prime 281 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (5, 1), (7, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_1783 : Nat.Prime 1783 := by
  apply lucas_sound (a := 10) (xs := [(2, 1), (3, 4), (11, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_67 : Nat.Prime 67 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (3, 1), (11, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_269 : Nat.Prime 269 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (67, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · exact prime_67

set_option maxRecDepth 20000 in
private theorem prime_193 : Nat.Prime 193 := by
  apply lucas_sound (a := 5) (xs := [(2, 6), (3, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_773 : Nat.Prime 773 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (193, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · exact prime_193

set_option maxRecDepth 20000 in
private theorem prime_149 : Nat.Prime 149 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (37, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_1193 : Nat.Prime 1193 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (149, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · exact prime_149

set_option maxRecDepth 20000 in
private theorem prime_3373 : Nat.Prime 3373 := by
  apply lucas_sound (a := 5) (xs := [(2, 2), (3, 1), (281, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_281

set_option maxRecDepth 20000 in
private theorem prime_163 : Nat.Prime 163 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (3, 4)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_389897 : Nat.Prime 389897 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (13, 1), (23, 1), (163, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_163

set_option maxRecDepth 20000 in
private theorem prime_3262409344415986211 : Nat.Prime 3262409344415986211 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (5, 1), (269, 1), (773, 1), (1193, 1), (3373, 1), (389897, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact prime_269
  · exact prime_773
  · exact prime_1193
  · exact prime_3373
  · exact prime_389897

set_option maxRecDepth 20000 in
private theorem prime_337 : Nat.Prime 337 := by
  apply lucas_sound (a := 10) (xs := [(2, 4), (3, 1), (7, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_751 : Nat.Prime 751 := by
  apply lucas_sound (a := 3) (xs := [(2, 1), (3, 1), (5, 3)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_58579 : Nat.Prime 58579 := by
  apply lucas_sound (a := 2) (xs := [(2, 1), (3, 1), (13, 1), (751, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_751

set_option maxRecDepth 20000 in
private theorem prime_234317 : Nat.Prime 234317 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (58579, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · exact prime_58579

set_option maxRecDepth 20000 in
private theorem prime_457 : Nat.Prime 457 := by
  apply lucas_sound (a := 13) (xs := [(2, 3), (3, 1), (19, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
private theorem prime_13711 : Nat.Prime 13711 := by
  apply lucas_sound (a := 6) (xs := [(2, 1), (3, 1), (5, 1), (457, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_457

set_option maxRecDepth 20000 in
private theorem prime_1809853 : Nat.Prime 1809853 := by
  apply lucas_sound (a := 5) (xs := [(2, 2), (3, 1), (11, 1), (13711, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_13711

set_option maxRecDepth 20000 in
private theorem prime_10859119 : Nat.Prime 10859119 := by
  apply lucas_sound (a := 3) (xs := [(2, 1), (3, 1), (1809853, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_1809853

set_option maxRecDepth 20000 in
private theorem prime_653284599041 : Nat.Prime 653284599041 := by
  apply lucas_sound (a := 3) (xs := [(2, 8), (5, 1), (47, 1), (10859119, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_10859119

set_option maxRecDepth 20000 in
private theorem prime_462900878677913750929 : Nat.Prime 462900878677913750929 := by
  apply lucas_sound (a := 11) (xs := [(2, 4), (3, 3), (7, 1), (234317, 1), (653284599041, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_234317
  · exact prime_653284599041

set_option maxRecDepth 20000 in
private theorem prime_36106268536877272572463 : Nat.Prime 36106268536877272572463 := by
  apply lucas_sound (a := 3) (xs := [(2, 1), (3, 1), (13, 1), (462900878677913750929, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_462900878677913750929

set_option maxRecDepth 20000 in
private theorem prime_1070767499729632395408962729 : Nat.Prime 1070767499729632395408962729 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (11, 1), (337, 1), (36106268536877272572463, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact prime_337
  · exact prime_36106268536877272572463

set_option maxRecDepth 20000 in
private theorem prime_890439167577846405129212033939215688765203472324672872121 : Nat.Prime 890439167577846405129212033939215688765203472324672872121 := by
  apply lucas_sound (a := 3) (xs := [(2, 3), (5, 1), (7, 1), (23, 1), (79, 1), (281, 1), (1783, 1), (3262409344415986211, 1), (1070767499729632395408962729, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_79
  · exact prime_281
  · exact prime_1783
  · exact prime_3262409344415986211
  · exact prime_1070767499729632395408962729

set_option maxRecDepth 20000 in
private theorem seedPrime : Nat.Prime 1454272161238683681127450712107767894181359647011258114106151524833563647084221 := by
  apply lucas_sound (a := 2) (xs := [(2, 2), (3, 1), (5, 1), (43, 1), (5417, 1), (1139861, 1), (102520567, 1), (890439167577846405129212033939215688765203472324672872121, 1)]) (by decide)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_5417
  · exact prime_1139861
  · exact prime_102520567
  · exact prime_890439167577846405129212033939215688765203472324672872121

private def Seed (m : ℕ) : Prop := (Nat.choose (2 * m) m - prime m).Prime

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 20000 in
private theorem prime_132 : prime 132 = 743 := by
  have hc : Nat.count Nat.Prime 743 = 131 := by decide
  have hp : Nat.Prime 743 := by decide
  change Nat.nth Nat.Prime 131 = 743
  rw [← hc]
  exact Nat.nth_count hp

set_option maxRecDepth 20000 in
private theorem seed_132 : Seed 132 := by
  unfold Seed
  rw [prime_132, Nat.choose_eq_factorial_div_factorial (by omega : 132 ≤ 2 * 132)]
  exact seedPrime

private def phiFast (n : ℕ) : ℕ := Nat.count n.Coprime n

private theorem phiFast_eq (n : ℕ) : phiFast n = n.totient :=
  Nat.count_eq_card_filter_range n.Coprime n

private def CheckAt (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ 4 * phiFast k + phiFast (n - k) = 528

private def checkRows (start : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => decide (0 < k ∧ k < start ∧
      4 * phiFast k + phiFast (start - k) = 528) && checkRows (start + 1) ks

private theorem checkRows_sound (ks : List ℕ) (start i : ℕ) (hi : i < ks.length)
    (h : checkRows start ks = true) : CheckAt (start + i) ks[i] := by
  induction ks generalizing start i with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [checkRows, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    cases i with
    | zero => simpa [CheckAt] using h.1
    | succ i =>
      have hi' : i < ks.length := by simp at hi; omega
      simpa only [List.getElem_cons_succ, Nat.add_succ, Nat.succ_add] using
        ih (start + 1) i hi' h.2

private def rows0 : List ℕ := [103, 79, 103, 195, 109, 91, 128, 384, 266, 95, 101, 69, 119, 244, 107, 61, 189, 236, 164, 79, 171, 232, 134, 89, 148, 111, 206, 147, 133, 31, 101, 65]

set_option maxRecDepth 20000 in
private theorem check0 : checkRows 411 rows0 = true := by decide

private def rows1 : List ℕ := [113, 212, 89, 43, 124, 308, 112, 43, 146, 49, 103, 206, 290, 49, 89, 73, 170, 69, 97, 350, 172, 95, 64, 286, 97, 35, 68, 43, 62, 39, 148, 25]

set_option maxRecDepth 20000 in
private theorem check1 : checkRows 443 rows1 = true := by decide

private def rows2 : List ℕ := [103, 19, 97, 45, 194, 95, 80, 33, 92, 27, 52, 117, 83, 308, 56, 194, 138, 206, 44, 350, 38, 85, 96, 194, 50, 208, 98, 51, 70, 135, 72, 59]

set_option maxRecDepth 20000 in
private theorem check2 : checkRows 475 rows2 = true := by decide

private def rows3 : List ℕ := [130, 396, 101, 195, 54, 208, 86, 69, 64, 35, 84, 25, 68, 39, 120, 37, 90, 3, 4, 33, 6, 224, 97, 218, 80, 77, 52, 178, 97, 77, 44, 73]

set_option maxRecDepth 20000 in
private theorem check3 : checkRows 507 rows3 = true := by decide

private def rows4 : List ℕ := [128, 13, 97, 57, 50, 318, 129, 13, 96, 21, 89, 39, 70, 81, 26, 21, 28, 45, 119, 7, 26, 9, 28, 188, 36, 135, 14, 7, 56, 9, 18, 166]

set_option maxRecDepth 20000 in
private theorem check4 : checkRows 539 rows4 = true := by decide

private def rows5 : List ℕ := [90, 206, 14, 194, 42, 111, 18, 206, 91, 35, 70, 117, 72, 39, 80, 3, 4, 81, 6, 25, 95, 43, 108, 158, 84]

set_option maxRecDepth 20000 in
private theorem check5 : checkRows 571 rows5 = true := by decide

private theorem checked_rows (n : ℕ) (hn : 411 ≤ n) (hu : n ≤ 595) :
    ∃ k, CheckAt n k := by
  by_cases h0 : n < 443
  · have hi : n - 411 < rows0.length := by change n - 411 < 32; omega
    have h := checkRows_sound rows0 411 (n - 411) hi check0
    rw [show 411 + (n - 411) = n by omega] at h
    exact ⟨_, h⟩
  by_cases h1 : n < 475
  · have hi : n - 443 < rows1.length := by change n - 443 < 32; omega
    have h := checkRows_sound rows1 443 (n - 443) hi check1
    rw [show 443 + (n - 443) = n by omega] at h
    exact ⟨_, h⟩
  by_cases h2 : n < 507
  · have hi : n - 475 < rows2.length := by change n - 475 < 32; omega
    have h := checkRows_sound rows2 475 (n - 475) hi check2
    rw [show 475 + (n - 475) = n by omega] at h
    exact ⟨_, h⟩
  by_cases h3 : n < 539
  · have hi : n - 507 < rows3.length := by change n - 507 < 32; omega
    have h := checkRows_sound rows3 507 (n - 507) hi check3
    rw [show 507 + (n - 507) = n by omega] at h
    exact ⟨_, h⟩
  by_cases h4 : n < 571
  · have hi : n - 539 < rows4.length := by change n - 539 < 32; omega
    have h := checkRows_sound rows4 539 (n - 539) hi check4
    rw [show 539 + (n - 539) = n by omega] at h
    exact ⟨_, h⟩
  · have hi : n - 571 < rows5.length := by change n - 571 < 25; omega
    have h := checkRows_sound rows5 571 (n - 571) hi check5
    rw [show 571 + (n - 571) = n by omega] at h
    exact ⟨_, h⟩

private theorem witness_small {n : ℕ} (hn : 411 ≤ n) (hmax : n ≤ 595) : 0 < a n := by
  classical
  obtain ⟨k, hk⟩ := checked_rows n hn hmax
  rcases hk with ⟨hk, hkn, he⟩
  simp only [phiFast_eq] at he
  have hm : k.totient + (n - k).totient / 4 = 132 := by omega
  have hd : 4 ∣ (n - k).totient := by omega
  apply Finset.card_pos.mpr
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk, hkn⟩, hd,
    by simpa only [hm, Seed] using seed_132⟩⟩

private theorem totient_bounds (n : ℕ) : n ≤ 2 * n.totient ^ 2 ∧
    (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ]
      have ht : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
      by_cases h : p = 2
      · subst p
        constructor
        · simp only [Nat.reduceSub, mul_one]
          nlinarith only [ht, Nat.mul_le_mul_left (2 ^ e) ht]
        · intro h
          exact (h (dvd_mul_left 2 (2 ^ e))).elim
      · have h3 : 3 ≤ p := by have := hp.two_le; omega
        have hsq : p ≤ (p - 1) ^ 2 := by
          have hsub : p - 1 + 1 = p := by omega
          have h2 : 2 ≤ p - 1 := by omega
          have hm := Nat.mul_le_mul_right (p - 1) h2
          nlinarith only [hm, hsub, h3]
        have hpow : p ^ e ≤ (p ^ e) ^ 2 := by
          have hm := Nat.mul_le_mul_left (p ^ e) ht
          simpa only [pow_two, mul_one] using hm
        have hb : p ^ e * p ≤ (p ^ e * (p - 1)) ^ 2 := by
          calc
            p ^ e * p ≤ p ^ e * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hsq
            _ ≤ (p ^ e) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hpow
            _ = (p ^ e * (p - 1)) ^ 2 := by rw [mul_pow]
        exact ⟨hb.trans (by omega), fun _ => hb⟩
  | coprime a b ha hb hc ia ib =>
    rw [Nat.totient_mul hc, mul_pow]
    have hno : ¬(2 ∣ a ∧ 2 ∣ b) := by
      rintro ⟨hda, hdb⟩
      have hh := Nat.dvd_gcd hda hdb
      rw [hc.gcd_eq_one] at hh
      exact (by decide : ¬ 2 ∣ (1 : ℕ)) hh
    constructor
    · by_cases hda : 2 ∣ a
      · calc
          a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 :=
            Nat.mul_le_mul ia.1 (ib.2 (fun hdb => hno ⟨hda, hdb⟩))
          _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
      · calc
          a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (ia.2 hda) ib.1
          _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
    · intro h
      exact Nat.mul_le_mul (ia.2 (fun hda => h (dvd_mul_of_dvd_left hda b)))
        (ib.2 (fun hdb => h (dvd_mul_of_dvd_right hdb a)))

private theorem witness_bound {n k m : ℕ} (hk : k ≤ n) (hdiv : 4 ∣ (n - k).totient)
    (hm : k.totient + (n - k).totient / 4 = m) : n ≤ 34 * m ^ 2 := by
  have h₁ : k.totient ≤ m := by omega
  have h₂ : (n - k).totient ≤ 4 * m := by omega
  have h₃ := (totient_bounds k).1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h₁ 2))
  have h₄ := (totient_bounds (n - k)).1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h₂ 2))
  have hsplit : n = k + (n - k) := by omega
  calc
    n = k + (n - k) := hsplit
    _ ≤ 2 * m ^ 2 + 2 * (4 * m) ^ 2 := Nat.add_le_add h₃ h₄
    _ = 34 * m ^ 2 := by ring

/-- Every proof of the original statement requires arbitrarily large prime-producing indices. -/
theorem seed_unbounded (h : ∀ n : ℕ, 410 < n → 0 < a n) (B : ℕ) :
    ∃ m > B, Seed m := by
  classical
  let n := 411 + 34 * B ^ 2
  have hn : 410 < n := by dsimp [n]; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (h n hn)
  obtain ⟨hkn, hd, hp⟩ := Finset.mem_filter.mp hk
  let m := k.totient + (n - k).totient / 4
  have hbound := witness_bound (Finset.mem_Ioo.mp hkn).2.le hd (rfl : _ = m)
  refine ⟨m, ?_, hp⟩
  by_contra! hsmall
  have hle := Nat.mul_le_mul_left 34 (Nat.pow_le_pow_left hsmall 2)
  dsimp [n] at hbound
  omega

/-- Even inputs beyond the verified interval. -/
def H1 : Prop := ∀ n : ℕ, 595 < n → n % 2 = 0 →
  ∃ k m : ℕ, 0 < k ∧ k < n ∧ 4 * k.totient + (n - k).totient = 4 * m ∧
    n ≤ 34 * m ^ 2 ∧ Seed m

/-- Odd inputs beyond the verified interval. -/
def H2 : Prop := ∀ n : ℕ, 595 < n → n % 2 = 1 →
  ∃ k m : ℕ, 0 < k ∧ k < n ∧ 4 * k.totient + (n - k).totient = 4 * m ∧
    n ≤ 34 * m ^ 2 ∧ Seed m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236256.main := by
  classical
  intro h₁ h₂ n hn
  by_cases hsmall : n ≤ 595
  · exact witness_small (by omega) hsmall
  have ht : ∃ k m : ℕ, 0 < k ∧ k < n ∧ 4 * k.totient + (n - k).totient = 4 * m ∧
      n ≤ 34 * m ^ 2 ∧ Seed m := by
    by_cases he : n % 2 = 0
    · exact h₁ n (by omega) he
    · exact h₂ n (by omega) (by omega)
  obtain ⟨k, m, hk, hkn, ht, _, hp⟩ := ht
  have hd : 4 ∣ (n - k).totient := by omega
  have hm : k.totient + (n - k).totient / 4 = m := by omega
  apply Finset.card_pos.mpr
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk, hkn⟩, hd,
    by simpa only [hm, Seed] using hp⟩⟩

end OMA.R_oeis_a236256_R1
