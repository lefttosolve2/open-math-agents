import OMAReductions.R_oeis_a288477_R1_H1_R1_H2_R1

/-!
This extends @dreadloop's finite prime-witness ranges to 262144.
For small witnesses, the kernel checks gcds against a common multiple of all
possible small divisors. Nine inputs use larger witnesses, certified by Lucas's
criterion with the same repeated-squaring method as the A196778 finite proofs.
-/

namespace OMA.R_oeis_a288477_R1_H1_R1_H2_R1_H2_R1

-- The least common multiple of 1 through 2110. Only divisibility is used.
private def blocker : ℕ :=
  7157821910559479446782184333080403164036344369425361987424795260679878977432243317412175254060578733078733721203471385294255589926995173089509853364430689122331754432497805974389583132966359737953654229720671885397677775885344372807556624744418856393129734250906720311083234411938557401182114574417384574603233747139029423512484286352045681672354323147953601399801992273599202680395877901971312696482430864554472515975694068543187555846582304593005386736770101737181413966761006518353494025692221651994832927024879867521591668805618419920559314688723314694665712005968461166848269136827397072086157944732140100473671535403838362268234408077071009169172210781956314107303831883372699230126785945358096646343463355594746041962481585005565992778164141266734964582799614579430550198449980737526714282811376345193370618767326996222525980059247766463203730172740186065043312285595203855799948311272755182025997451520000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem blocker_dvd (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 2110) : d ∣ blocker := by
  have h : ∀ j : Fin 2110, j.val + 1 ∣ blocker := by decide +kernel
  have he : d - 1 + 1 = d := by omega
  simpa only [he] using h ⟨d - 1, by omega⟩

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 2111 ^ 2 ∧ n.gcd blocker = 1)

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  obtain ⟨hn, hb, hg⟩ : 2 ≤ n ∧ n < 2111 ^ 2 ∧ n.gcd blocker = 1 := of_decide_eq_true h
  by_contra hp
  have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hlow := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hhigh : n.minFac ≤ 2110 := by
    by_contra! hbad
    have hsq := Nat.pow_le_pow_left (show 2111 ≤ n.minFac by omega) 2
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (blocker_dvd n.minFac (by omega) hhigh)
  rw [hg] at hd
  have := Nat.dvd_one.mp hd
  omega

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

private def lucasTest (p a : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 56) && (pm p a 56 (p - 1) == 1) &&
    ((xs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    xs.all (fun x => pm p a 56 ((p - 1) / x.1) != 1)

private theorem cast_pow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private theorem certify (p a : ℕ) (xs : List (ℕ × ℕ)) (h : lucasTest p a xs = true)
    (hprime : ∀ q ∈ xs.map Prod.fst, q.Prime) : p.Prime := by
  simp only [lucasTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp, hpbound⟩, ha⟩, hprod⟩, hall⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one hp, ← pm_spec p a 56 _ (by omega)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨_, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxprime := hprime _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
    subst q
    rw [ne_eq, cast_pow_eq_one hp, ← pm_spec p a 56 _ ((Nat.div_le_self _ _).trans_lt (by omega))]
    exact hall x hx

private theorem prime_2147530001 : Nat.Prime 2147530001 := by
  apply certify 2147530001 12 [(2, 4), (5, 4), (7, 1), (11, 1), (2789, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_268492607 : Nat.Prime 268492607 := by
  apply certify 268492607 5 [(2, 1), (71, 1), (1890793, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_8418313 : Nat.Prime 8418313 := by
  apply certify 8418313 5 [(2, 3), (3, 2), (7, 1), (16703, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_33673253 : Nat.Prime 33673253 := by
  apply certify 33673253 2 [(2, 2), (8418313, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact prime_8418313

private theorem prime_8518709 : Nat.Prime 8518709 := by
  apply certify 8518709 2 [(2, 2), (11, 1), (193607, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_8529299 : Nat.Prime 8529299 := by
  apply certify 8529299 2 [(2, 1), (227, 1), (18787, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_16937677 : Nat.Prime 16937677 := by
  apply certify 16937677 14 [(2, 2), (3, 2), (7, 1), (67213, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_67283543 : Nat.Prime 67283543 := by
  apply certify 67283543 5 [(2, 1), (41, 1), (823, 1), (997, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_551572529 : Nat.Prime 551572529 := by
  apply certify 551572529 3 [(2, 4), (13, 1), (2651791, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_4503599627590523 : Nat.Prime 4503599627590523 := by
  apply certify 4503599627590523 2 [(2, 1), (937, 1), (4357, 1), (551572529, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_551572529 | exact primeTest_sound (by decide +kernel) | decide +kernel

private theorem prime_8624009 : Nat.Prime 8624009 := by
  apply certify 8624009 3 [(2, 3), (1078001, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact primeTest_sound (by decide +kernel) | decide +kernel

private def HasWitness (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ((m + 2 ^ k + 1).Prime ∨ (m + 2 ^ k - 1).Prime)

private def exceptions : List ℕ := [11588, 14288, 29705, 32525, 35173, 40115, 43670, 55007, 58850]

private theorem exception_sound {i : ℕ} (h : i ∈ exceptions) : HasWitness (4 * i) := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨31, by decide, Or.inl prime_2147530001⟩
  · exact ⟨28, by decide, Or.inr prime_268492607⟩
  · exact ⟨25, by decide, Or.inl prime_33673253⟩
  · exact ⟨23, by decide, Or.inl prime_8518709⟩
  · exact ⟨23, by decide, Or.inr prime_8529299⟩
  · exact ⟨24, by decide, Or.inl prime_16937677⟩
  · exact ⟨26, by decide, Or.inr prime_67283543⟩
  · exact ⟨52, by decide, Or.inr prime_4503599627590523⟩
  · exact ⟨23, by decide, Or.inl prime_8624009⟩

private def hit (m k : ℕ) : Bool :=
  primeTest (m + 2 ^ k + 1) || primeTest (m + 2 ^ k - 1)

private def search (m : ℕ) : Bool := (List.range 22).any fun j => hit m (j + 1)

private theorem search_sound {m : ℕ} (h : search m = true) : HasWitness m := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
  refine ⟨j + 1, by omega, ?_⟩
  rcases Bool.or_eq_true_iff.mp hj with hp | hp
  · exact Or.inl (primeTest_sound hp)
  · exact Or.inr (primeTest_sound hp)

private def pass (i : ℕ) : Bool :=
  decide ((4 * i) % 3 = 0) || (decide (i ∈ exceptions) || search (4 * i))

private def scan (i : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => pass i && scan (i + 1) n

private theorem scan_sound {i n j : ℕ} (h : scan i n = true)
    (hi : i ≤ j) (hj : j < i + n) (hm : (4 * j) % 3 ≠ 0) : HasWitness (4 * j) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      change (pass i && scan (i + 1) n) = true at h
      obtain ⟨hnow, hnext⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : i = j
      · subst i
        have h : (decide (j ∈ exceptions) || search (4 * j)) = true := by simpa [pass, hm] using hnow
        rcases Bool.or_eq_true_iff.mp h with hex | hs
        · exact exception_sound (of_decide_eq_true hex)
        · exact search_sound hs
      · exact ih hnext (by omega) (by omega)

private def block (b : ℕ) : Prop := scan (4097 + 256 * b) 256 = true

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem checked₀ (b : ℕ) (hb : b < 60) : block b := by
  unfold block
  interval_cases b <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem checked₁ (b : ℕ) (hl : 60 ≤ b) (hb : b < 120) : block b := by
  unfold block
  interval_cases b <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem checked₂ (b : ℕ) (hl : 120 ≤ b) (hb : b < 180) : block b := by
  unfold block
  interval_cases b <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem checked₃ (b : ℕ) (hl : 180 ≤ b) (hb : b < 240) : block b := by
  unfold block
  interval_cases b <;> decide +kernel

private theorem finite_range {m : ℕ} (hlo : 16384 < m) (hhi : m ≤ 262144)
    (hfour : m % 4 = 0) (hthree : m % 3 ≠ 0) : HasWitness m := by
  let i := m / 4
  have hm : m = 4 * i := by dsimp [i]; omega
  have hl : 4097 ≤ i := by omega
  have hh : i ≤ 65536 := by omega
  let b := (i - 4097) / 256
  have hb : b < 240 := by dsimp [b]; omega
  have hchecked : block b := by
    by_cases h0 : b < 60
    · exact checked₀ b h0
    by_cases h1 : b < 120
    · exact checked₁ b (by omega) h1
    by_cases h2 : b < 180
    · exact checked₂ b (by omega) h2
    exact checked₃ b (by omega) hb
  rw [hm] at hthree ⊢
  exact scan_sound hchecked (by dsimp [b]; omega) (by dsimp [b]; omega) hthree

/-- Remaining eligible moduli congruent to one modulo three. -/
def H1 : Prop := ∀ m : ℕ, 262144 < m → m < 247371098958 → m % 4 = 0 → m % 3 = 1 →
  ∃ k : ℕ, 1 ≤ k ∧ ((m + 2 ^ k + 1).Prime ∨ (m + 2 ^ k - 1).Prime)

/-- Remaining eligible moduli congruent to two modulo three. -/
def H2 : Prop := ∀ m : ℕ, 262144 < m → m < 247371098958 → m % 4 = 0 → m % 3 = 2 →
  ∃ k : ℕ, 1 ≤ k ∧ ((m + 2 ^ k + 1).Prime ∨ (m + 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a288477_R1_H1_R1_H2_R1.H2 := by
  intro one two m hlo hhi hfour hthree
  by_cases hb : m ≤ 262144
  · exact finite_range hlo hb hfour hthree
  · by_cases hm : m % 3 = 1
    · exact one m (by omega) hhi hfour hm
    · exact two m (by omega) hhi hfour (by omega)

end OMA.R_oeis_a288477_R1_H1_R1_H2_R1_H2_R1
