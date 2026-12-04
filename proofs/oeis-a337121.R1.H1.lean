import OMAReductions.R_oeis_a337121_R1

-- Credit: @IgorShishkin12

open OMA.S_oeis_a337121

namespace OMA.A337121

/-- Trial-division primality test (`Nat.Prime` itself is not kernel-reducible). -/
private def allUp (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => f d && allUp f k (d + 1)

private theorem allUp_iff (f : ℕ → Bool) (k d : ℕ) :
    allUp f k d = true ↔ ∀ j, d ≤ j → j < d + k → f j = true := by
  induction k generalizing d with
  | zero =>
    simp only [allUp, true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    simp only [allUp, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact h1
      · exact h2 j hlt (by omega)
    · intro h
      refine ⟨h d le_rfl (by omega), fun j hj1 hj2 => h j (by omega) (by omega)⟩

private def allUpTo (n : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else f d && allUpTo n f k (d + 1)

private theorem allUpTo_iff (n : ℕ) (f : ℕ → Bool) (k d : ℕ) :
    allUpTo n f k d = true ↔ ∀ j, d ≤ j → j < d + k → n < j * j ∨ f j = true := by
  induction k generalizing d with
  | zero =>
    simp only [allUpTo, true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    simp only [allUpTo]
    split_ifs with hlt
    · simp only [true_iff]
      intro j hj1 _
      exact Or.inl (lt_of_lt_of_le hlt (le_trans (Nat.mul_le_mul_left d hj1)
        (Nat.mul_le_mul_right j hj1)))
    · simp only [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj1 hj2
        rcases eq_or_lt_of_le hj1 with rfl | hlt'
        · exact Or.inr h1
        · exact h2 j (by omega) (by omega)
      · intro h
        refine ⟨?_, fun j hj1 hj2 => h j (by omega) (by omega)⟩
        rcases h d le_rfl (by omega) with h1 | h1
        · exact absurd h1 hlt
        · exact h1

private def P (n : ℕ) : Bool :=
  decide (2 ≤ n) && allUpTo n (fun d => decide (d < 2 ∨ ¬ d ∣ n)) (n + 1) 0

private theorem P_iff (n : ℕ) : P n = true ↔ Nat.Prime n := by
  simp only [P, Bool.and_eq_true, decide_eq_true_eq, allUpTo_iff]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hle hdv => ?_⟩
    have hsq : m * m ≤ n := Nat.le_sqrt.1 hle
    have hmn : m ≤ n := le_trans (by nlinarith) hsq
    rcases h m (by omega) (by omega) with h1 | h1 | h1
    · nlinarith
    · omega
    · exact h1 hdv
  · intro hp
    refine ⟨hp.two_le, fun d _ hd => ?_⟩
    rcases lt_or_ge d 2 with h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_or_ge n (d * d) with h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr fun hdv => ?_)
        have h1 := (Nat.prime_def.mp hp).2 d hdv
        have h2 := hp.two_le
        rcases h1 with rfl | rfl <;> nlinarith

/-- `nextPrime` with the kernel-reducible primality test. -/
private def nextPrimeP (p : ℕ) : ℕ :=
  ((List.range (2 * p + 2)).find? fun q => decide (p < q ∧ P q = true)).getD 0

private theorem nextPrime_eq_nextPrimeP (p : ℕ) : nextPrime p = nextPrimeP p := by
  simp only [nextPrime, nextPrimeP, P_iff]

private theorem find?_range_eq (n q : ℕ) (f : ℕ → Bool) (hq : q < n) (hf : f q = true)
    (hmin : ∀ r, r < q → f r = false) : (List.range n).find? f = some q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | heq
    · rw [ih hlt]
      rfl
    · have hnone : (List.range n).find? f = none := by
        rw [List.find?_eq_none]
        intro r hr
        rw [List.mem_range] at hr
        simp [hmin r (by omega)]
      rw [hnone, ← heq]
      simp [hf]

/-- Certificate that `q` is the least prime above `p`. -/
private def linkCond (p q : ℕ) : Bool :=
  decide (p < q ∧ q ≤ 2 * p ∧ P q = true) &&
  allUp (fun r => decide (r ≤ p ∨ P r = false)) q 0

private theorem nextPrime_of (p q : ℕ) (h : linkCond p q = true) : nextPrime p = q := by
  simp only [linkCond, Bool.and_eq_true, decide_eq_true_eq, allUp_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, hmin⟩ := h
  have hfind : (List.range (2 * p + 2)).find? (fun r => decide (p < r ∧ P r = true)) = some q := by
    refine find?_range_eq (2 * p + 2) q _ (by omega) ?_ ?_
    · have : p < q ∧ P q = true := ⟨h1, h3⟩
      simp [this]
    · intro r hr
      rcases hmin r (by omega) (by omega) with h | h
      · have : ¬ (p < r ∧ P r = true) := fun ⟨hlt, _⟩ => by omega
        simp [this]
      · have : ¬ (p < r ∧ P r = true) := fun ⟨_, hp⟩ => by simp [h] at hp
        simp [this]
  rw [nextPrime_eq_nextPrimeP]
  unfold nextPrimeP
  rw [hfind]
  rfl

/-- Consecutive prime pairs `(p, nextPrime p)` from `2` up to `541`. -/
private def links : List (ℕ × ℕ) := [(2, 3), (3, 5), (5, 7), (7, 11), (11, 13), (13, 17), (17, 19), (19, 23), (23, 29), (29, 31), (31, 37), (37, 41), (41, 43), (43, 47), (47, 53), (53, 59), (59, 61), (61, 67), (67, 71), (71, 73), (73, 79), (79, 83), (83, 89), (89, 97), (97, 101), (101, 103), (103, 107), (107, 109), (109, 113), (113, 127), (127, 131), (131, 137), (137, 139), (139, 149), (149, 151), (151, 157), (157, 163), (163, 167), (167, 173), (173, 179), (179, 181), (181, 191), (191, 193), (193, 197), (197, 199), (199, 211), (211, 223), (223, 227), (227, 229), (229, 233), (233, 239), (239, 241), (241, 251), (251, 257), (257, 263), (263, 269), (269, 271), (271, 277), (277, 281), (281, 283), (283, 293), (293, 307), (307, 311), (311, 313), (313, 317), (317, 331), (331, 337), (337, 347), (347, 349), (349, 353), (353, 359), (359, 367), (367, 373), (373, 379), (379, 383), (383, 389), (389, 397), (397, 401), (401, 409), (409, 419), (419, 421), (421, 431), (431, 433), (433, 439), (439, 443), (443, 449), (449, 457), (457, 461), (461, 463), (463, 467), (467, 479), (479, 487), (487, 491), (491, 499), (499, 503), (503, 509), (509, 521), (521, 523), (523, 541), (541, 547)]

private theorem links_len : links.length = 100 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem links_ok : links.all (fun x => linkCond x.1 x.2) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem links_shift : ∀ i : Fin 99,
    (links[i.val]'(by have := links_len; omega)).2 =
      (links[i.val + 1]'(by have := links_len; omega)).1 := by decide +kernel

private theorem chain : ∀ (k : ℕ) (hk : k < 100),
    prime0 k = (links[k]'(by have := links_len; omega)).1 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prime0, ih (by omega)]
    have hlink : nextPrime (links[k]'(by have := links_len; omega)).1 =
        (links[k]'(by have := links_len; omega)).2 :=
      nextPrime_of _ _ (List.all_eq_true.mp links_ok _ (List.getElem_mem (by have := links_len; omega)))
    exact hlink.trans (links_shift ⟨k, by omega⟩)

private theorem pr_eq (n q b : ℕ) (hn : n ≤ 100) (h : links[n - 1]? = some (q, b)) : pr n = q := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, h⟩ := h
  have hc := chain (n - 1) (by have := links_len; omega)
  rw [h] at hc
  dsimp only at hc
  exact hc

private theorem M_eq (d m : ℕ) (hd : 0 < d) (hm1 : 1 ≤ m)
    (hm : m = 1 ∨ (P m = true ∧ d % m = 0 ∧ m ≠ 2))
    (hmax : ∀ y, m < y → y ≠ 2 → y ≤ d → ¬ (d % y = 0 ∧ P y = true)) : M d = m := by
  have hs : (d.primeFactors.filter (fun p => p ≠ 2)).sup id ≤ m := by
    refine Finset.sup_le fun y hy => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hy
    obtain ⟨⟨hyp, hyd, _⟩, hy2⟩ := hy
    by_contra hlt
    exact hmax y (Nat.lt_of_not_ge (by simpa using hlt)) hy2 (Nat.le_of_dvd hd hyd)
      ⟨Nat.mod_eq_zero_of_dvd hyd, (P_iff y).2 hyp⟩
  rcases hm with rfl | ⟨hpm, hdm, hm2⟩
  · unfold M
    exact Nat.max_eq_left (by omega)
  · have hmem : m ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨(P_iff m).1 hpm, Nat.dvd_of_mod_eq_zero hdm, by omega⟩
    have hle : m ≤ (d.primeFactors.filter (fun p => p ≠ 2)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hmem, hm2⟩)
    have hsm : (d.primeFactors.filter (fun p => p ≠ 2)).sup id = m := le_antisymm hs hle
    unfold M
    rw [hsm]
    exact Nat.max_eq_right (by have := ((P_iff m).1 hpm).two_le; omega)

/-- One certificate: the target prime `q = pr n` and a witness pair `(p1, p2)` with
`M (p1 - p2) = m`. -/
private structure Rec where
  n : ℕ
  q : ℕ
  b : ℕ
  p1 : ℕ
  p2 : ℕ
  m : ℕ

private def ok (x : Rec) : Bool :=
  let d := x.p1 - x.p2
  decide (x.n ≤ 100 ∧ links[x.n - 1]? = some (x.q, x.b)) &&
    (P x.p1 && (P x.p2 && (decide (1 ≤ x.m) &&
      (decide (x.p1 ≠ 2 ∧ x.p2 ≠ 2 ∧ x.p2 < x.p1 ∧ 0 < d ∧ x.p2 < x.p1 + x.m ∧
        x.p1 + x.p2 = x.q + x.m ∧ x.p1 < x.q ∧ x.p2 < x.q) &&
        (decide (x.m = 1 ∨ (P x.m = true ∧ d % x.m = 0 ∧ x.m ≠ 2)) &&
          allUp (fun y => decide (y ≤ x.m ∨ y = 2 ∨ ¬ (d % y = 0 ∧ P y = true))) (d + 1) 0)))))

private def W : List Rec := [
  ⟨4, 7, 11, 5, 3, 1⟩, ⟨5, 11, 13, 7, 5, 1⟩, ⟨6, 13, 17, 11, 5, 3⟩, ⟨7, 17, 19, 13, 7, 3⟩,
  ⟨8, 19, 23, 17, 7, 5⟩, ⟨9, 23, 29, 19, 7, 3⟩, ⟨10, 29, 31, 19, 13, 3⟩, ⟨11, 31, 37, 23, 13, 5⟩,
  ⟨12, 37, 41, 23, 17, 3⟩, ⟨13, 41, 43, 31, 17, 7⟩, ⟨14, 43, 47, 29, 19, 5⟩, ⟨15, 47, 53, 31, 19, 3⟩,
  ⟨16, 53, 59, 37, 23, 7⟩, ⟨17, 59, 61, 43, 19, 3⟩, ⟨18, 61, 67, 41, 23, 3⟩, ⟨19, 67, 71, 41, 31, 5⟩,
  ⟨20, 71, 73, 43, 31, 3⟩, ⟨21, 73, 79, 47, 29, 3⟩, ⟨22, 79, 83, 47, 37, 5⟩, ⟨23, 83, 89, 59, 31, 7⟩,
  ⟨24, 89, 97, 73, 19, 3⟩, ⟨25, 97, 101, 53, 47, 3⟩, ⟨26, 101, 103, 61, 47, 7⟩, ⟨27, 103, 107, 59, 47, 3⟩,
  ⟨28, 107, 109, 67, 43, 3⟩, ⟨29, 109, 113, 59, 53, 3⟩, ⟨30, 113, 127, 67, 53, 7⟩, ⟨31, 127, 131, 71, 61, 5⟩,
  ⟨32, 131, 137, 73, 61, 3⟩, ⟨33, 137, 139, 73, 67, 3⟩, ⟨34, 139, 149, 83, 59, 3⟩, ⟨35, 149, 151, 79, 73, 3⟩,
  ⟨36, 151, 157, 83, 73, 5⟩, ⟨37, 157, 163, 89, 71, 3⟩, ⟨38, 163, 167, 89, 79, 5⟩, ⟨39, 167, 173, 97, 73, 3⟩,
  ⟨40, 173, 179, 97, 83, 7⟩, ⟨41, 179, 181, 103, 79, 3⟩, ⟨42, 181, 191, 101, 83, 3⟩, ⟨43, 191, 193, 113, 83, 5⟩,
  ⟨44, 193, 197, 107, 89, 3⟩, ⟨45, 197, 199, 103, 97, 3⟩, ⟨46, 199, 211, 107, 97, 5⟩, ⟨47, 211, 223, 113, 103, 5⟩,
  ⟨48, 223, 227, 137, 103, 17⟩, ⟨49, 227, 229, 127, 103, 3⟩, ⟨50, 229, 233, 127, 107, 5⟩, ⟨51, 233, 239, 127, 113, 7⟩,
  ⟨52, 239, 241, 139, 113, 13⟩, ⟨53, 241, 251, 131, 113, 3⟩, ⟨54, 251, 257, 151, 103, 3⟩, ⟨55, 257, 263, 157, 103, 3⟩,
  ⟨56, 263, 269, 139, 127, 3⟩, ⟨57, 269, 271, 163, 109, 3⟩, ⟨58, 271, 277, 163, 113, 5⟩, ⟨59, 277, 281, 149, 131, 3⟩,
  ⟨60, 281, 283, 151, 137, 7⟩, ⟨61, 283, 293, 149, 139, 5⟩, ⟨62, 293, 307, 157, 139, 3⟩, ⟨63, 307, 311, 173, 137, 3⟩,
  ⟨64, 311, 313, 163, 151, 3⟩, ⟨65, 313, 317, 167, 149, 3⟩, ⟨66, 317, 331, 163, 157, 3⟩, ⟨67, 331, 337, 173, 163, 5⟩,
  ⟨68, 337, 347, 173, 167, 3⟩, ⟨69, 347, 349, 193, 167, 13⟩, ⟨70, 349, 353, 179, 173, 3⟩, ⟨71, 353, 359, 229, 131, 7⟩,
  ⟨72, 359, 367, 199, 173, 13⟩, ⟨73, 367, 373, 191, 181, 5⟩, ⟨74, 373, 379, 197, 179, 3⟩, ⟨75, 379, 383, 239, 151, 11⟩,
  ⟨76, 383, 389, 223, 167, 7⟩, ⟨77, 389, 397, 199, 193, 3⟩, ⟨78, 397, 401, 211, 191, 5⟩, ⟨79, 401, 409, 211, 197, 7⟩,
  ⟨80, 409, 419, 239, 193, 23⟩, ⟨81, 419, 421, 223, 199, 3⟩, ⟨82, 421, 431, 233, 193, 5⟩, ⟨83, 431, 433, 223, 211, 3⟩,
  ⟨84, 433, 439, 233, 211, 11⟩, ⟨85, 439, 443, 281, 199, 41⟩, ⟨86, 443, 449, 239, 211, 7⟩, ⟨87, 449, 457, 229, 223, 3⟩,
  ⟨88, 457, 461, 233, 227, 3⟩, ⟨89, 461, 463, 241, 227, 7⟩, ⟨90, 463, 467, 239, 229, 5⟩, ⟨91, 467, 479, 241, 229, 3⟩,
  ⟨92, 479, 487, 257, 229, 7⟩, ⟨93, 487, 491, 251, 241, 5⟩, ⟨94, 491, 499, 263, 233, 5⟩, ⟨95, 499, 503, 263, 239, 3⟩,
  ⟨96, 503, 509, 269, 241, 7⟩, ⟨97, 509, 521, 283, 229, 3⟩, ⟨98, 521, 523, 271, 257, 7⟩, ⟨99, 523, 541, 269, 257, 3⟩,
  ⟨100, 541, 547, 281, 263, 3⟩,
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem W_ok : ∀ i : Fin 97, (W[i.val]'(i.isLt)).n = i.val + 4 ∧
    ok (W[i.val]'(i.isLt)) = true := by decide +kernel

private theorem card_pos_of_ok (x : Rec) (h : ok x = true) : 0 < a x.n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, allUp_iff] at h
  obtain ⟨⟨hn, hpt⟩, hp1, hp2, hm1, ⟨hne1, hne2, hlt, hd, hs1, hs2, hq1, hq2⟩, hmc, hmax⟩ := h
  have hpr : pr x.n = x.q := pr_eq x.n x.q x.b hn hpt
  have hM : M (x.p1 - x.p2) = x.m :=
    M_eq (x.p1 - x.p2) x.m hd hm1 hmc fun y hy hy2 hle =>
      ((hmax y (by omega) (by omega)).resolve_left (by omega)).resolve_left hy2
  have hmem : (x.p1, x.p2) ∈ ((Finset.range (pr x.n)) ×ˢ (Finset.range (pr x.n))).filter
      (fun y : ℕ × ℕ => Nat.Prime y.1 ∧ Nat.Prime y.2 ∧ y.1 ≠ 2 ∧ y.2 ≠ 2 ∧ y.2 < y.1 ∧
        y.2 < y.1 + M (y.1 - y.2) ∧ y.1 + y.2 = pr x.n + M (y.1 - y.2)) := by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hpr, hM]
    exact ⟨(P_iff _).1 hp1, (P_iff _).1 hp2, hne1, hne2, hlt, by omega, by omega⟩
  exact Finset.card_pos.mpr ⟨(x.p1, x.p2), hmem⟩

end OMA.A337121

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n hn1 hn2
  let i : Fin 97 := ⟨n - 4, by omega⟩
  obtain ⟨hni, hok⟩ := OMA.A337121.W_ok i
  rcases hx : OMA.A337121.W[i.val]'(i.isLt) with ⟨n', q, b, p1, p2, m⟩
  rw [hx] at hni hok
  dsimp only at hni
  have hn' : n' = n := by have : n' = n - 4 + 4 := hni; omega
  have hpos : 0 < a n' := OMA.A337121.card_pos_of_ok ⟨n', q, b, p1, p2, m⟩ hok
  rwa [hn'] at hpos
