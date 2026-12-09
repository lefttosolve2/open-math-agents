import OMAStatements.S_oeis_a356457

open OMA.S_oeis_a356457

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else noDivFrom n (d + 1) fuel

private lemma noDivFrom_true_iff (n d fuel : ℕ) (hd : 2 ≤ d) (hf : n ≤ d + fuel) :
    noDivFrom n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, true_iff]
    intro k hdk hkn
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    have : n < d * d := by nlinarith
    omega
  | succ f ih =>
    simp only [noDivFrom]
    split_ifs with h1 h2
    · simp only [true_iff]
      intro k hdk hkn
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
    · rw [ih (d + 1) (by omega) (by omega)]
      constructor
      · intro h k hdk hkn
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact fun hdvd => h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h k (by omega) hkn
      · intro h k hdk hkn
        exact h k (by omega) hkn

private def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 n

private lemma fastPrime_eq (n : ℕ) : fastPrime n = decide n.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [noDivFrom_true_iff n 2 n le_rfl (by omega)]
  constructor
  · rintro ⟨h2, hnd⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, ?_⟩
    intro m hm2 hmn hm
    rcases hm with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega
    rcases le_or_gt m k with hmk | hkm
    · exact hnd m hm2 (by nlinarith) ⟨k, hk⟩
    · exact hnd k hk2 (by nlinarith) ⟨m, by linarith⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro k hk2 hkn hdvd
    rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hself
    · omega
    · subst hself; nlinarith

private def fastSqrtLoop (m k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 =>
    if (k + 1) * (k + 1) ≤ m then fastSqrtLoop m (k + 1) fuel else k

private lemma fastSqrtLoop_spec (m k fuel : ℕ) (hk : k * k ≤ m) (hf : m ≤ (k + fuel) * (k + fuel)) :
    let r := fastSqrtLoop m k fuel
    r * r ≤ m ∧ m < (r + 1) * (r + 1) := by
  induction fuel generalizing k with
  | zero =>
    simp only [fastSqrtLoop]
    refine ⟨hk, ?_⟩
    have : m ≤ k * k := by simpa using hf
    nlinarith
  | succ f ih =>
    simp only [fastSqrtLoop]
    split_ifs with h1
    · exact ih (k + 1) h1 (by convert hf using 2 <;> ring)
    · exact ⟨hk, by omega⟩

private def fastSqrt (m : ℕ) : ℕ := fastSqrtLoop m 0 m

private lemma fastSqrt_eq (m : ℕ) : fastSqrt m = m.sqrt := by
  have h := fastSqrtLoop_spec m 0 m (by simp) (by nlinarith)
  exact Nat.eq_sqrt.mpr h

private def fastRC (m : ℕ) : ℕ :=
  let candidates := (List.range (fastSqrt m + 1)).filter fastPrime
  ((candidates.flatMap fun p => candidates.map fun q => (p, q)).filter
    fun (p, q) =>
      let r := (m - p * q) / (p + q)
      decide (p < q) && decide (q < r) && fastPrime r && decide (p * q + q * r + p * r = m)).length

private lemma fastRC_eq (m : ℕ) : fastRC m = representationCount m := by
  unfold fastRC representationCount
  dsimp only
  have hs : fastSqrt m = m.sqrt := fastSqrt_eq m
  have hp : fastPrime = (fun p => decide p.Prime) := funext fastPrime_eq
  rw [hs, hp]
  congr 1
  apply List.filter_congr
  intro pq _
  rcases pq with ⟨p, q⟩
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private lemma fastRC_491 : fastRC 491 = 5 := by decide

private lemma fastRC_311 : 5 ≤ fastRC 311 := by decide

private lemma fastRC_ne_5_range (a b : ℕ) :
    ((List.range b).drop a).all (fun x => decide (fastRC x ≠ 5)) = true →
    ∀ x, a ≤ x → x < b → fastRC x ≠ 5 := by
  intro hall x hax hxb
  have hmem : x ∈ (List.range b).drop a := by
    rw [List.mem_iff_getElem]
    refine ⟨x - a, ?_, ?_⟩
    · simp only [List.length_drop, List.length_range]; omega
    · simp only [List.getElem_drop, List.getElem_range]; omega
  have := List.all_eq_true.mp hall x hmem
  exact of_decide_eq_true this

private lemma c0 : ((List.range 100).drop 0).all (fun x => decide (fastRC x ≠ 5)) = true := by decide
private lemma c1 : ((List.range 200).drop 100).all (fun x => decide (fastRC x ≠ 5)) = true := by decide
private lemma c2 : ((List.range 300).drop 200).all (fun x => decide (fastRC x ≠ 5)) = true := by decide
private lemma c3 : ((List.range 400).drop 300).all (fun x => decide (fastRC x ≠ 5)) = true := by decide
private lemma c4 : ((List.range 491).drop 400).all (fun x => decide (fastRC x ≠ 5)) = true := by decide

private lemma rc_ne_5_lt_491 (x : ℕ) (hx : x < 491) : representationCount x ≠ 5 := by
  rw [← fastRC_eq]
  by_cases h0 : x < 100
  · exact fastRC_ne_5_range 0 100 c0 x (by omega) h0
  · by_cases h1 : x < 200
    · exact fastRC_ne_5_range 100 200 c1 x (by omega) h1
    · by_cases h2 : x < 300
      · exact fastRC_ne_5_range 200 300 c2 x (by omega) h2
      · by_cases h3 : x < 400
        · exact fastRC_ne_5_range 300 400 c3 x (by omega) h3
        · exact fastRC_ne_5_range 400 491 c4 x (by omega) hx

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356457.main) := by
  intro hmain
  have hleast : IsLeast {x : ℕ | 0 < x ∧ representationCount x = 5} 491 := by
    refine ⟨⟨by omega, by rw [← fastRC_eq]; exact fastRC_491⟩, ?_⟩
    intro x hx
    by_contra hlt
    exact rc_ne_5_lt_491 x (by omega) hx.2
  have hres := (hmain 5 491 (by omega) hleast).2
  have h311 : 5 ≤ representationCount 311 := by rw [← fastRC_eq]; exact fastRC_311
  have hle : 491 ≤ 311 := hres.2 ⟨by omega, h311⟩
  omega
