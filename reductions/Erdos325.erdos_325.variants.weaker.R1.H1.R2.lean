import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1

/-! For k=e*d with odd d≥3, fixing the e-th and k-th power sums leaves at most the square
of a divisor count possible triples. This controls a growing window of linear
sums without assuming the sharp sixth moment. -/

-- Reduction Erdos325.erdos_325.variants.weaker.R1.H1.R2 of step Erdos325.erdos_325.variants.weaker.R1.H1
-- Credit: @magnusbjorklof

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R2

open Filter Asymptotics Finset

/-- For k=e*d, with e the 2-part of k: only collisions whose e-th moments differ by more than
a positive power of the box side remain to bound. -/
def H1 : Prop := ∀ δ > (0 : ℝ), ∀ e d : ℕ, e ∈ ({1,2,4,8} : Finset ℕ) → 3 ≤ d → Odd d → e*d < 26 →
    ∃ C ≥ (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
      let S := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
      let f := fun t : ℕ × ℕ × ℕ => t.1^(e*d) + t.2.1^(e*d) + t.2.2^(e*d)
      let s := fun t : ℕ × ℕ × ℕ => t.1^e + t.2.1^e + t.2.2^e
      (((S ×ˢ S).filter (fun p => f p.1 = f p.2 ∧ s p.2 ∉ Icc (s p.1 - ⌊(B : ℝ)^(δ/2)⌋₊) (s p.1 + ⌊(B : ℝ)^(δ/2)⌋₊))).card : ℝ)
        ≤ C * (B : ℝ)^3 * (B : ℝ)^δ

/-- The three pure powers of two in the assigned range. -/
def H2 : Prop := ∀ ε > (0 : ℝ), ∀ k ∈ ({4,8,16} : Finset ℕ),
    (fun x : ℕ => (x : ℝ)^((3/k : ℝ)-ε)) =O[atTop]
      (fun x => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/proofs/Erdos325.erdos_325.variants.weaker.R1.H1.R1.H2.lean#L12-L22 (via LTS Wiki)
theorem one_add_le_exp (c : ℝ) (hc : 0 < c) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 + 1 / c) * Real.exp (e * c) := by
  have h1 : (1 : ℝ) + e * c ≤ Real.exp (e * c) := by
    have := Real.add_one_le_exp (e * c); linarith
  have hc' : 0 < 1 / c := by positivity
  have hec : 0 ≤ (e : ℝ) * c := by positivity
  have h2 : (1 + 1 / c) * (1 + e * c) = 1 + e * c + 1 / c + e := by
    field_simp
    ring
  calc (e : ℝ) + 1 ≤ (1 + 1 / c) * (1 + e * c) := by rw [h2]; linarith
    _ ≤ (1 + 1 / c) * Real.exp (e * c) := by gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/proofs/Erdos325.erdos_325.variants.weaker.R1.H1.R1.H2.lean#L24-L50 (via LTS Wiki)
theorem per_prime (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ) + 1 ≤ (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2) else 1) *
      ((p : ℝ) ^ e) ^ ε := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← Real.rpow_pow_comm hp0]
  split_ifs with h
  · have hl : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
    have h2 : Real.exp (e * (ε * Real.log 2)) ≤ ((p : ℝ) ^ ε) ^ e := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow (by norm_num) hp2 hε.le
    calc (e : ℝ) + 1 ≤ (1 + 1 / (ε * Real.log 2)) * Real.exp (e * (ε * Real.log 2)) :=
          one_add_le_exp _ hl e
      _ ≤ _ := by gcongr
  · push_neg at h
    have hP : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hP hε.le
    have h3 : (e : ℝ) + 1 ≤ 2 ^ e := by
      have := e.lt_two_pow_self
      exact_mod_cast this
    rw [one_mul]
    exact h3.trans (pow_le_pow_left₀ (by norm_num) h2 e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/proofs/Erdos325.erdos_325.variants.weaker.R1.H1.R1.H2.lean#L52-L83 (via LTS Wiki)
theorem div_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ K * (m : ℝ) ^ ε := by
  have hl : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
  have hK0 : (1 : ℝ) ≤ 1 + 1 / (ε * Real.log 2) := by
    have : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith
  refine ⟨(1 + 1 / (ε * Real.log 2)) ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, one_le_pow₀ hK0, fun m hm => ?_⟩
  have hm' : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
    have := Nat.factorization_prod_pow_eq_self hm
    rw [Nat.prod_factorization_eq_prod_primeFactors] at this
    conv_lhs => rw [← this]
    push_cast
    rfl
  rw [Nat.card_divisors hm, hm', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  push_cast
  calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ m.primeFactors, ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2)
          else 1) * ((p : ℝ) ^ (m.factorization p)) ^ ε) := by
        refine prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
        exact per_prime ε hε p (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = (∏ p ∈ m.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2)
          else 1)) * ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ε :=
        prod_mul_distrib
    _ ≤ (1 + 1 / (ε * Real.log 2)) ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ *
          ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ε := by
        gcongr
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        apply pow_le_pow_right₀ hK0
        calc (m.primeFactors.filter (· < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card :=
              card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/proofs/Erdos325.erdos_325.variants.weaker.R1.H1.R1.H2.lean#L204-L209 (via LTS Wiki)
theorem card_filter_prod {α β : Type*} (s : Finset α) (t : Finset β) (P : α × β → Prop)
    [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, (t.filter (fun y => P (x, y))).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [card_eq_sum_ones, sum_filter]

private theorem pair_divides (a b c k : ℕ) (ho : Odd k) :
    a+b ∣ (a+b+c)^k - (a^k+b^k+c^k) := by
  have h₁ : a^k+b^k+c^k ≡ c^k [MOD a+b] := by
    simpa using ((ho.nat_add_dvd_pow_add_pow a b).modEq_zero_nat.add_right (c^k))
  have h₂ : a+b+c ≡ c [MOD a+b] := by
    simpa using ((Nat.modulus_modEq_zero (n:=a+b)).add_right c)
  exact (h₁.trans (h₂.pow k).symm).dvd'

private theorem strict_power_sum {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 2 ≤ k) :
    a^k+b^k < (a+b)^k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m+1 := ⟨k-1, by omega⟩
  have h := pow_add_pow_le (Nat.zero_le a) (Nat.zero_le b) (show m ≠ 0 by omega)
  rw [hm, pow_succ, pow_succ, pow_succ]
  calc _ < (a^m+b^m)*(a+b) := by
         nlinarith [Nat.mul_pos (pow_pos ha m) hb, Nat.zero_le (b^m*a)]
       _ ≤ _ := Nat.mul_le_mul_right _ h

/-- At fixed first and kth moments, two pair sums are divisors of the same
positive integer D, and recover the ordered triple. -/
theorem moment_fiber {k B s v : ℕ} (ho : Odd k) (hD : s^k-v ≠ 0) :
    ((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B).filter (fun t : ℕ × ℕ × ℕ =>
      t.1^k+t.2.1^k+t.2.2^k = v ∧ t.1+t.2.1+t.2.2 = s)).card ≤ (s^k-v).divisors.card^2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => (t.1+t.2.1,t.1+t.2.2))
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨hv, hs⟩ := (mem_filter.mp ht).2
    change a^k+b^k+c^k = v at hv
    change a+b+c = s at hs
    subst v
    subst s
    apply mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨pair_divides a b c k ho, hD⟩,
      Nat.mem_divisors.mpr ⟨by simpa only [add_right_comm a, add_right_comm (a^k)]
                                 using pair_divides a c b k ho, hD⟩⟩
  · rintro ⟨a,b,c⟩ h₁ ⟨d,e,f⟩ h₂ hEq
    have H₁ : a+b+c = s := (mem_filter.mp h₁).2.2
    have H₂ : d+e+f = s := (mem_filter.mp h₂).2.2
    obtain ⟨h₃,h₄⟩ : a+b = d+e ∧ a+c = d+f := Prod.mk.inj hEq
    congr 1 <;> (first | omega | congr 1 <;> omega)

theorem near_lower_moment (δ : ℝ) (hδ : 0 < δ) (e d : ℕ) (he : 0 < e) (hd3 : 3 ≤ d) (ho : Odd d) :
    ∃ C ≥ (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
      let S := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
      let f := fun t : ℕ × ℕ × ℕ => t.1^(e*d)+t.2.1^(e*d)+t.2.2^(e*d)
      let s := fun t : ℕ × ℕ × ℕ => t.1^e+t.2.1^e+t.2.2^e
      (((S ×ˢ S).filter (fun p => f p.1 = f p.2 ∧ s p.2 ∈ Icc (s p.1 - ⌊(B : ℝ)^(δ/2)⌋₊) (s p.1 + ⌊(B : ℝ)^(δ/2)⌋₊))).card : ℝ)
        ≤ C * (B : ℝ)^3 * (B : ℝ)^δ := by
  let k := e*d
  have hk : 0 < k := Nat.mul_pos he (by omega)
  let r : ℝ := (δ/2)/(2*(k : ℝ))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨K,hK,hd⟩ := div_bound r hr
  refine ⟨3*K^2*(3:ℝ)^(δ/2),by positivity,?_⟩
  intro B hB S f s
  rw [card_filter_prod]
  push_cast
  let w := ⌊(B : ℝ)^(δ/2)⌋₊
  let W (x : ℕ × ℕ × ℕ) := Icc (s x-w) (s x+w)
  have single_fiber (u v : ℕ) :
      ((S.filter (fun y => f y = v ∧ s y = u)).card : ℝ) ≤ K^2*(3*(B:ℝ))^(δ/2) := by
    by_cases hmem : (S.filter (fun y => f y = v ∧ s y = u)).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hmem]
      simp only [card_empty, Nat.cast_zero]
      positivity
    obtain ⟨⟨a,b,c⟩,ht⟩ := hmem
    obtain ⟨hx, hval, hsum⟩ := mem_filter.mp ht
    subst v
    subst u
    change (a,b,c) ∈ Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B at hx
    simp only [mem_product, mem_Icc] at hx
    obtain ⟨ha,hb,hc⟩ := hx
    let u := a^e+b^e+c^e
    let v := a^(e*d)+b^(e*d)+c^(e*d)
    let D := u^d-v
    have hpos : D ≠ 0 := by
      have h₁ := strict_power_sum (pow_pos ha.1 e) (pow_pos hb.1 e) (show 2 ≤ d by omega)
      have h₂ := pow_add_pow_le (Nat.zero_le (a^e+b^e)) (Nat.zero_le (c^e)) (show d ≠ 0 by omega)
      dsimp [D,u,v]
      rw [pow_mul a, pow_mul b, pow_mul c]
      omega
    let lift := fun t : ℕ × ℕ × ℕ => (t.1^e,t.2.1^e,t.2.2^e)
    let Y := Icc 1 (B^e) ×ˢ Icc 1 (B^e) ×ˢ Icc 1 (B^e)
    let A := S.filter (fun y => f y = v ∧ s y = u)
    let A' := Y.filter (fun t => t.1^d+t.2.1^d+t.2.2^d = v ∧ t.1+t.2.1+t.2.2 = u)
    have hmap : A.card ≤ A'.card := by
      apply card_le_card_of_injOn lift
      · rintro ⟨l,m,n⟩ h
        obtain ⟨hbox,hv,hu⟩ := mem_filter.mp h
        obtain ⟨hl,hm,hn⟩ : (1 ≤ l ∧ l ≤ B) ∧ (1 ≤ m ∧ m ≤ B) ∧ (1 ≤ n ∧ n ≤ B) := by
          simpa only [S,mem_product,mem_Icc] using hbox
        have box {z : ℕ} (hz : 1 ≤ z ∧ z ≤ B) : z^e ∈ Icc 1 (B^e) :=
          mem_Icc.mpr ⟨one_le_pow₀ hz.1,Nat.pow_le_pow_left hz.2 e⟩
        refine mem_filter.mpr ⟨mem_product.mpr ⟨box hl,mem_product.mpr ⟨box hm,box hn⟩⟩, ?_, hu⟩
        simpa only [f,lift,pow_mul] using hv
      · rintro ⟨l,m,n⟩ _ ⟨l',m',n'⟩ _ hh
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
        obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
        have H {x y : ℕ} (h : x^e = y^e) : x = y := (Nat.pow_left_injective (by omega : e ≠ 0)) h
        exact Prod.ext (H h₁) (Prod.ext (H h₂) (H h₃))
    have hM : ((S.filter (fun y => f y = f (a,b,c) ∧ s y = s (a,b,c))).card : ℝ)
        ≤ (D.divisors.card : ℝ)^2 := by
      exact_mod_cast hmap.trans (moment_fiber (B:=B^e) ho hpos)
    have hu : u ≤ 3*(B^e) := by
      dsimp [u]
      have h₁ := Nat.pow_le_pow_left ha.2 e
      have h₂ := Nat.pow_le_pow_left hb.2 e
      have h₃ := Nat.pow_le_pow_left hc.2 e
      omega
    have he3 : 3 ≤ (3:ℕ)^e := le_self_pow₀ (by decide) he.ne'
    have hmax : D ≤ (3*B)^k := by
      calc _ ≤ u^d := Nat.sub_le _ _
           _ ≤ ((3*B)^e)^d := Nat.pow_le_pow_left (by
                rw [mul_pow]
                exact hu.trans (Nat.mul_le_mul_right _ he3)) d
           _ = _ := (pow_mul _ e d).symm
    have hR : (D : ℝ) ≤ (3*(B:ℝ))^k := by exact_mod_cast hmax
    have hL : (D.divisors.card : ℝ) ≤ K * (((3*(B:ℝ))^k)^r) :=
      (hd _ hpos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR hr.le) (by linarith))
    calc _ ≤ (K * (((3*(B:ℝ))^k)^r))^2 := hM.trans (pow_le_pow_left₀ (by positivity) hL 2)
         _ = _ := by
           rw [mul_pow]
           congr 1
           rw [← Real.rpow_natCast (3*(B:ℝ)) k, ← Real.rpow_mul (by positivity),
             ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
           congr 1
           dsimp [r]
           field_simp
  have hw : (w:ℝ) ≤ (B:ℝ)^(δ/2) := Nat.floor_le (by positivity)
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hOne := Real.one_le_rpow hB' (show 0 ≤ δ/2 by linarith)
  have point (x : ℕ × ℕ × ℕ) :
      ((S.filter (fun y => f x = f y ∧ s y ∈ W x)).card : ℝ) ≤
        3*(B:ℝ)^(δ/2)*(K^2*(3*(B:ℝ))^(δ/2)) := by
    have hc : (W x).card ≤ 2*w+1 := by
      change (Icc (s x-w) (s x+w)).card ≤ _
      rw [Nat.card_Icc]
      omega
    have hc' : ((W x).card : ℝ) ≤ 3*(B:ℝ)^(δ/2) := by
      have hh : ((W x).card : ℝ) ≤ 2*(w:ℝ)+1 := by exact_mod_cast hc
      linarith
    have counted := sum_card_fiberwise_eq_card_filter (S.filter (fun y => f x = f y)) (W x) s
    simp only [filter_filter] at counted
    rw [← counted, Nat.cast_sum]
    calc _ ≤ ∑ _u ∈ W x, K^2*(3*(B:ℝ))^(δ/2) := by
           refine sum_le_sum fun u _ => ?_
           simpa only [eq_comm] using single_fiber u (f x)
         _ = ((W x).card : ℝ) * (K^2*(3*(B:ℝ))^(δ/2)) := by rw [sum_const, nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)
  calc _ ≤ ∑ _x ∈ S, 3*(B:ℝ)^(δ/2)*(K^2*(3*(B:ℝ))^(δ/2)) := sum_le_sum (fun x _ => point x)
       _ = _ := by
         rw [sum_const, nsmul_eq_mul, Real.mul_rpow (by norm_num) (by positivity)]
         have hcard : S.card = B^3 := OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_cube B
         rw [hcard, Nat.cast_pow]
         have hsplit : (B:ℝ)^(δ/2) * (B:ℝ)^(δ/2) = (B:ℝ)^δ := by
           rw [← Real.rpow_add (by positivity : 0 < (B:ℝ))]
           congr 1
           ring
         linear_combination (3*K^2 * (3:ℝ)^(δ/2) * (B:ℝ)^3) * hsplit

-- Box-to-asymptotic argument adapted from @kamijyojapan, sibling reduction R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/reductions/Erdos325.erdos_325.variants.weaker.R1.H1.R1.lean#L43-L109
theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R1.H1 := by
  intro hcross heven ε hε k hk hk'
  have degrees : ∀ n : Fin 26, 3 ≤ n.val →
      n.val ∈ ({4,8,16} : Finset ℕ) ∨ ∃ e : Fin 9, ∃ d : Fin 26,
        e.val ∈ ({1,2,4,8} : Finset ℕ) ∧ 3 ≤ d.val ∧ Odd d.val ∧ n.val = e.val*d.val := by decide +kernel
  obtain htwo | ⟨e,d,he,hd3,hodd,hkfac⟩ := degrees ⟨k,hk'⟩ hk
  · exact heven ε hε k htwo
  change k = e.val*d.val at hkfac
  subst k
  have hepos : 0 < e.val := by simp at he; omega
  obtain ⟨C,hC,h₁⟩ := hcross ε hε e.val d.val he hd3 hodd hk'
  obtain ⟨D,hD,h₂⟩ := near_lower_moment ε hε e.val d.val hepos hd3 hodd
  let k := e.val*d.val
  refine IsBigO.of_bound (216 * (C + D)) ?_
  filter_upwards [eventually_ge_atTop (6 ^ k)] with x hx
  obtain ⟨B,hB,hBx,hxB⟩ := OMA.R_Erdos325_erdos_325_variants_weaker_R1.exists_B k (by omega) x hx
  let S := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
  let f := fun t : ℕ × ℕ × ℕ => t.1^k+t.2.1^k+t.2.2^k
  let s := fun t : ℕ × ℕ × ℕ => t.1^e.val+t.2.1^e.val+t.2.2^e.val
  let E := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  let P := fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => s p.2 ∉ Icc (s p.1 - ⌊(B : ℝ)^(ε/2)⌋₊) (s p.1 + ⌊(B : ℝ)^(ε/2)⌋₊)
  have hsplit : ((E.filter P).card : ℝ) + (E.filter (fun p => ¬ P p)).card = E.card := by
    exact_mod_cast E.card_filter_add_card_filter_not P
  have hE : (E.card : ℝ) ≤ (C + D) * (B : ℝ)^3 * (B : ℝ)^ε := calc
    _ = _ := hsplit.symm
    _ ≤ _ := add_le_add (by simpa only [E, P, filter_filter] using h₁ B hB)
      (by simpa only [E, P, filter_filter, not_not] using h₂ B hB)
    _ = _ := by ring
  have hCS := OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_sq_le_card_image_mul S f
  have hcard : S.card = B ^ 3 := OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_cube B
  rw [hcard] at hCS
  have hCS' : ((B : ℝ) ^ 3) ^ 2 ≤ ((S.image f).card : ℝ) * E.card := by
    exact_mod_cast hCS
  have hI : ((S.image f).card : ℝ) ≤ (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by
    exact_mod_cast OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_image_le k B x hBx
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hEnergy := mul_le_mul hI hE (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbox : (B : ℝ) ^ 3 ≤ (C + D) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) *
      (B : ℝ) ^ ε := by
    apply le_of_mul_le_mul_right (a := (B : ℝ) ^ 3) _ (by positivity)
    calc
      (B : ℝ) ^ 3 * (B : ℝ) ^ 3 = ((B : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ _ := hCS'.trans hEnergy
      _ = _ := by ring
  have hsmall : B ≤ x := by
    have hBk : B ≤ B ^ k := le_self_pow₀ hB (by omega)
    omega
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ B)
    (show (B : ℝ) ≤ x by exact_mod_cast hsmall) hε.le
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hxpos, div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
  calc
    (x : ℝ) ^ (3 / k : ℝ) ≤ 216 * (B : ℝ) ^ 3 := hxB
    _ ≤ _ := mul_le_mul_of_nonneg_left hbox (by norm_num : (0 : ℝ) ≤ 216)
    _ ≤ 216 * ((C + D) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) * (x : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)
    _ = _ := by ring

end OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R2
