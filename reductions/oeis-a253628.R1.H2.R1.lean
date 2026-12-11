import OMAReductions.R_oeis_a253628_R1

/-!
# Necessary support sizes for a composite solution to OEIS A253628

Compare each Euler factor to 948/947. Above the cutoff every adjusted
factor is at most one. Below it we may insert any missing admissible
prime. Two Fermat tests suffice as necessary conditions. In the tight
case we also exclude multiples of three to remove 561. The tables
correspond to whether 3 occurs, 5 is the least prime, or both are absent.

Credit: @JohnnyHBomb
-/

namespace OMA.R_oeis_a253628_R1_H2_R1

/-- The first possible quotient. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
    (∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q + 1) → 121 ≤ S.card →
    (∏ p ∈ S, (p + 1)) ≠ 3 * (∏ p ∈ S, p) + 1

/-- Higher odd quotients have a much larger minimum support. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
    (∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q + 1) → 601 ≤ S.card →
    ∀ k : ℕ, 5 ≤ k → Odd k → (∏ p ∈ S, (p + 1)) ≠ k * (∏ p ∈ S, p) + 1

lemma product_eval (n : ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ Finset.range n, f p) =
      Nat.rec (motive := fun _ => ℕ) 1 (fun i x => x * f i) n := by
  induction n with
  | zero => simp
  | succ i ih => rw [Finset.prod_range_succ, ih]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3600000 in
lemma table (T : Finset ℕ)
    (ht : T = (Finset.range 947).filter (fun p => 3 ≤ p ∧ 2^p % p = 2 % p ∧ 3^p % p = 3 % p ∧ (p+1)%3 ≠ 0) ∨
          T = (Finset.range 947).filter (fun p => 5 ≤ p ∧ p%3 ≠ 0 ∧ 2^p % p = 2 % p ∧ 3^p % p = 3 % p ∧ (p+1)%5 ≠ 0) ∨
          T = (Finset.range 947).filter (fun p => 7 ≤ p ∧ 2^p % p = 2 % p ∧ 3^p % p = 3 % p)) :
    (∏ p ∈ T, ((p+1)*947)) * 948^120 ≤ 3 * 947^120 * (∏ p ∈ T, (p*948)) := by
  rcases ht with rfl | rfl | rfl <;>
    rw [Finset.prod_filter, Finset.prod_filter, product_eval, product_eval] <;> decide +kernel

lemma tail : 3 * 948^480 ≤ 5 * 947^480 := by decide +kernel

/-- The adjusted product can only increase on replacing S by T. -/
lemma compare (S T : Finset ℕ)
    (ht : ∀ p ∈ T, 0 < p ∧ p < 947) (hc : ∀ p ∈ S, p < 947 → p ∈ T) :
    (∏ p ∈ S, (((p : ℚ)+1)*947/(p*948))) ≤
      ∏ p ∈ T, (((p : ℚ)+1)*947/(p*948)) := by
  refine le_trans (b := ∏ p ∈ S ∩ T, (((p : ℚ)+1)*947/(p*948))) ?_ ?_
  · apply Finset.prod_le_prod_of_subset_of_le_one (Finset.inter_subset_left)
      (fun _ _ => by positivity)
    intro p hp hout
    have h : 947 ≤ p := le_of_not_gt fun h => hout (Finset.mem_inter.mpr ⟨hp, hc p hp h⟩)
    have h' : (947:ℚ) ≤ p := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith : 0 < (p:ℚ)*948)]
    linarith
  · apply Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_right)
      (fun _ _ => by positivity)
    intro p hp _
    have h : (0:ℚ) < p := by exact_mod_cast (ht p hp).1
    have h' : (p:ℚ) < 947 := by exact_mod_cast (ht p hp).2
    rw [le_div_iff₀ (by positivity : 0 < (p:ℚ)*948)]
    linarith

lemma envelope (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q + 1) :
    (∏ p ∈ S, (((p : ℚ)+1)*947/(p*948))) ≤ 3 * (947/948 : ℚ)^120 := by
  have test (p : ℕ) (hp : p ∈ S) (a : ℕ) : a^p % p = a % p := by
    have : Fact p.Prime := ⟨(hs p hp).1⟩
    change a^p ≡ a [MOD p]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]
  have choose : ∃ T : Finset ℕ, (∀ p ∈ T, 0 < p ∧ p < 947) ∧
      (∀ p ∈ S, p < 947 → p ∈ T) ∧
      (∏ p ∈ T, ((p+1)*947)) * 948^120 ≤ 3 * 947^120 * (∏ p ∈ T, (p*948)) := by
    by_cases h3 : 3 ∈ S
    · refine ⟨(Finset.range 947).filter (fun p => 3 ≤ p ∧ 2^p % p = 2 % p ∧ 3^p % p = 3 % p ∧ (p+1)%3 ≠ 0),
        ?_, ?_, table _ (.inl rfl)⟩
      · intro p hp
        obtain ⟨h, h', _⟩ := Finset.mem_filter.mp hp
        exact ⟨by omega, Finset.mem_range.mp h⟩
      · exact fun p hp h => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr h, (hs p hp).2, test p hp 2, test p hp 3, fun hz => hc _ h3 _ hp (Nat.dvd_of_mod_eq_zero hz)⟩
    have h5 : ∀ p ∈ S, 5 ≤ p := by
      intro p hp
      obtain ⟨hp', hle⟩ := hs p hp
      have hn : p ≠ 3 := by rintro rfl; contradiction
      have hn' : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp'
      omega
    by_cases hm : 5 ∈ S
    · refine ⟨(Finset.range 947).filter (fun p => 5 ≤ p ∧ p%3 ≠ 0 ∧ 2^p % p = 2 % p ∧ 3^p % p = 3 % p ∧ (p+1)%5 ≠ 0),
        ?_, ?_, table _ (.inr (.inl rfl))⟩
      · intro p hp
        obtain ⟨h, h', _⟩ := Finset.mem_filter.mp hp
        exact ⟨by omega, Finset.mem_range.mp h⟩
      · intro p hp h
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, h5 p hp, ?_, test p hp 2,
          test p hp 3, fun hz => hc _ hm _ hp (Nat.dvd_of_mod_eq_zero hz)⟩
        intro hz
        have := (Nat.dvd_prime (hs p hp).1).mp (Nat.dvd_of_mod_eq_zero hz)
        have := h5 p hp
        omega
    refine ⟨(Finset.range 947).filter (fun p => 7 ≤ p ∧ 2^p % p = 2 % p ∧ 3^p % p = 3 % p),
      ?_, ?_, table _ (.inr (.inr rfl))⟩
    · intro p hp
      obtain ⟨h, h', _⟩ := Finset.mem_filter.mp hp
      exact ⟨by omega, Finset.mem_range.mp h⟩
    · intro p hp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, ?_, test p hp 2, test p hp 3⟩
      have hn : p ≠ 5 := by rintro rfl; contradiction
      have hn' : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) (hs _ hp).1
      have := h5 _ hp
      omega
  obtain ⟨T, ht, hi, he⟩ := choose
  refine (compare S T ht hi).trans ?_
  have hpos : 0 < ∏ p ∈ T, ((p : ℚ)*948) :=
    Finset.prod_pos fun p hp => mul_pos (by exact_mod_cast (ht p hp).1) (by norm_num)
  rw [Finset.prod_div_distrib, div_pow, ← mul_div_assoc, div_le_div_iff₀ hpos (by positivity)]
  exact_mod_cast he

/-- Both bounds are unconditional, independent of the two remaining cases. -/
lemma support_bound (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q + 1) (k : ℕ) (hk : 3 ≤ k)
    (he : (∏ p ∈ S, (p + 1)) = k * (∏ p ∈ S, p) + 1) :
    121 ≤ S.card ∧ (5 ≤ k → 601 ≤ S.card) := by
  have hprod : 0 < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hs p hp).1.pos
  have he' : (k:ℚ) * (∏ p ∈ S, (p:ℚ)) < ∏ p ∈ S, ((p:ℚ)+1) := by
    have h : k * (∏ p ∈ S, p) < ∏ p ∈ S, (p+1) := by omega
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
      using (Nat.cast_lt (α := ℚ)).mpr h
  have hlt : (k:ℚ) * (947/948:ℚ)^S.card < 3 * (947/948:ℚ)^120 := by
    refine lt_of_lt_of_le ?_ (envelope S hs hc)
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, div_pow, ← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (k * (∏ p ∈ S, (p:ℚ))) * 947^S.card * 948^S.card := by ring
      _ < _ := by gcongr
  have mono : ∀ a b : ℕ, a ≤ b → (947/948:ℚ)^b ≤ (947/948:ℚ)^a :=
    fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  constructor
  · by_contra! h
    apply hlt.not_ge
    exact mul_le_mul (by exact_mod_cast hk) (mono _ _ (by omega)) (by positivity) (by positivity)
  · intro h5
    by_contra! h
    apply hlt.not_ge
    calc
      _ ≤ 5 * (947/948:ℚ)^600 := by
        have aux : (3:ℚ) ≤ 5 * (947/948:ℚ)^480 := by
          rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
          exact_mod_cast tail
        rw [show 600 = 480 + 120 by rfl, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right aux (by positivity)
      _ ≤ _ := mul_le_mul (by exact_mod_cast h5) (mono _ _ (by omega))
        (by positivity) (by positivity)

lemma gap (S : Finset ℕ) (hs : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, p) + S.card ≤ ∏ p ∈ S, (p + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hs a (Finset.mem_insert_self _ _)
    have hs : ∀ p ∈ S, 0 < p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have h₀ := ih hs
    have h₁ : 0 < ∏ p ∈ S, p := Finset.prod_pos hs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    nlinarith [Nat.mul_le_mul_left (a+1) h₀]

theorem main : H1 → H2 → OMA.R_oeis_a253628_R1.H2 := by
  intro h1 h2 n hn _ hsq hc hcard hm
  have hn0 : 0 < n := by omega
  obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_ne
    (show 1 < n.primeFactors.card by omega) 2
  have hqeven : 2 ∣ q + 1 := by
    obtain ⟨j, hj⟩ := (Nat.mem_primeFactors.mp hq).1.odd_of_ne_two hq2
    exact ⟨j+1, by omega⟩
  have hS : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1
    have h2p : p ≠ 2 := by
      rintro rfl
      exact hc _ hp _ hq hqeven
    exact ⟨h, by have := h.two_le; omega⟩
  have heven : 2 ∣ OMA.S_oeis_a253628.psi n :=
    hqeven.trans (OMA.R_oeis_a253628_R1.succ_dvd_psi hq)
  have hrad := Nat.prod_primeFactors_of_squarefree hsq
  have hpsi : OMA.S_oeis_a253628.psi n = ∏ p ∈ n.primeFactors, (p + 1) := by
    unfold OMA.S_oeis_a253628.psi
    rw [hrad, Nat.div_self hn0, one_mul]
  let k := OMA.S_oeis_a253628.psi n / n
  have he : OMA.S_oeis_a253628.psi n = k * n + 1 := by
    have h := Nat.mod_add_div (OMA.S_oeis_a253628.psi n) n
    rw [hm, add_comm, mul_comm n] at h
    exact h.symm
  have hkodd : Odd k := by
    rw [Nat.odd_iff]
    by_contra h
    have hd : 2 ∣ k := by omega
    have hd' : 2 ∣ k * n := dvd_mul_of_dvd_left hd _
    omega
  have hk : 3 ≤ k := by
    have hg := gap n.primeFactors fun p hp => (hS p hp).1.pos
    rw [hrad, ← hpsi] at hg
    have hk1 : k ≠ 1 := by
      intro h
      rw [h, one_mul] at he
      omega
    obtain ⟨r, hr⟩ := hkodd
    omega
  have heq : (∏ p ∈ n.primeFactors, (p + 1)) = k * (∏ p ∈ n.primeFactors, p) + 1 := by
    rw [hrad, ← hpsi, he]
  obtain ⟨hb, hg⟩ := support_bound _ hS hc k hk heq
  by_cases h : k = 3
  · exact h1 _ hS hc hb (h ▸ heq)
  have hk5 : 5 ≤ k := by have := Nat.odd_iff.mp hkodd; omega
  exact h2 _ hS hc (hg hk5) k hk5 hkodd heq

end OMA.R_oeis_a253628_R1_H2_R1
