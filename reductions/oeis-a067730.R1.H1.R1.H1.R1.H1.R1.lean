import OMAReductions.R_oeis_a067730_R1_H1_R1_H1_R1

/-!
# A067730: the positive Pell branch

Credit: @para1lel. Parent by @loopstudioapp (#65499). For a bounded
check in the parent family see @hafidh561 #164166. Compare @bdolan02
#231124 for a different square class. The trial gcd and Euler comparison
adapt our work on A377879 and A067843 (#268401).

Write n=2y²=s²−1. The prime factors of n−1 and n+1 have respective
residues {1,7} and {1,3} modulo 8. Period certificates remove twelve
more candidates on the left and, when y is prime to 15, sixteen on the
right. Compare the resulting Euler products with the contribution of
16, 144 or 400 to the central divisor sum. One neighbor must have at
least 263 distinct prime factors, or 710 when 3 or 5 divides y.
A factorial lower bound then excludes the initial Pell indices.
Both unbounded index tests below remain open.
-/

namespace OMA.R_oeis_a067730_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction


private lemma pell_form {s y : ℕ} (h : s^2=2*y^2+1) :
    ∃ m : ℕ, (s,y) = Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
      (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2)) m ∧ y ≤ 6^m := by
  have bounds (a b : ℕ) (hab : a^2 = 2*b^2+1) :
      (a = 1 ∧ b = 0) ∨ (2 ≤ b ∧ 2*a ≤ 3*b) := by
    by_cases hb : b = 0
    · subst b
      exact Or.inl ⟨by nlinarith, rfl⟩
    by_cases hb1 : b = 1
    · subst b
      by_cases ha : a ≤ 1 <;> nlinarith
    have hb2 : 2 ≤ b := by omega
    refine Or.inr ⟨hb2, ?_⟩
    by_contra! hlt
    nlinarith [Nat.pow_le_pow_left hlt.le 2, Nat.pow_le_pow_left hb2 2]
  induction y using Nat.strong_induction_on generalizing s with
  | h y ih =>
    rcases bounds s y h with ⟨rfl, rfl⟩ | ⟨hy, hs⟩
    · exact ⟨0, rfl, by decide⟩
    by_cases hy2 : y = 2
    · subst y
      have : s = 3 := by nlinarith
      subst s
      exact ⟨1, rfl, by decide⟩
    have low : 4*y ≤ 3*s := by
      by_contra! hlt
      nlinarith [Nat.pow_le_pow_left hlt.le 2]
    have ys : y < s := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2]
    let u := 3*s - 4*y
    let v := 3*y - 2*s
    have eqs : s = 3*u + 4*v := by omega
    have eqy : y = 2*u + 3*v := by omega
    have hlt : v < y := by omega
    have hp : u^2 = 2*v^2+1 := by
      rw [eqs, eqy] at h
      nlinarith only [h]
    obtain ⟨m, he, hm⟩ := ih v hlt (s := u) hp
    refine ⟨m+1, ?_, ?_⟩
    · refine Eq.trans ?_ (congrArg (fun a : ℕ × ℕ => (3*a.1+4*a.2,2*a.1+3*a.2)) he)
      exact Prod.ext eqs eqy
    · rcases bounds u v hp with ⟨hu, hv⟩ | ⟨_, huv⟩
      · omega
      rw [pow_succ]
      omega

private lemma pell_y_even {s y : ℕ} (h : s^2=2*y^2+1) : Even y := by
  obtain ⟨m, he, -⟩ := pell_form h
  rw [show y = _ from congrArg Prod.snd he]
  clear he
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih => exact (even_two.mul_right _).add (ih.mul_left _)

private lemma residue70 {s y : ℕ} (h : s^2=2*y^2+1) (hy : 0<y) :
    (∀ p ∈ (2*y^2-1).primeFactors, p%8=1 ∨ p%8=7) ∧
    (∀ p ∈ (s^2).primeFactors, p%8=1 ∨ p%8=3) := by
  constructor
  · intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp⟩
    have hy2 := pow_pos hy 2
    have hs : s ^ 2 = (2 * y ^ 2 - 1) + 2 := by omega
    have hn : p ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_two_iff hn).mp
    refine ⟨(s : ZMod p), ?_⟩
    rw [← pow_two, ← Nat.cast_pow, hs, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add, Nat.cast_ofNat]
  · intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp⟩
    rw [h] at hd
    have hn : p ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_neg_two_iff hn).mp
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    refine ⟨2 * (y : ZMod p), ?_⟩
    linear_combination -2 * hz

-- Adapted from the prime-power comparison in our A65 Abundant.lean, necessary_product.
private lemma euler70 {m : ℕ} (hm : 0 < m) :
    sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * (∏ p ∈ m.primeFactors, p) := by
  have hprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have h : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) * (p-1)) ≤
      ∏ p ∈ m.primeFactors, p^m.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  rwa [prod_mul_distrib, prod_mul_distrib, hsprod, hprod] at h

private lemma center70 {y : ℕ} (hy : 0 < y) (he : Even y) :
    31*(2*y^2) ≤ 8*sigma 1 (4*y^2) ∧
    (3 ∣ y → 403*(2*y^2) ≤ 72*sigma 1 (4*y^2)) ∧
    (5 ∣ y → 961*(2*y^2) ≤ 200*sigma 1 (4*y^2)) := by
  have scale (a b : ℕ) (ha : a ∣ y) (hb : sigma 1 (4*a^2) = b) :
      b*(2*y^2) ≤ (2*a^2)*sigma 1 (4*y^2) := by
    obtain ⟨k, hk⟩ := ha
    have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hy : 0 < a*k)
    have h : k^2 * sigma 1 (4*a^2) ≤ sigma 1 (4*y^2) := by
      rw [sigma_one_apply, sigma_one_apply, mul_sum]
      calc
        _ = ∑ d ∈ (4*a^2).divisors.image (k^2 * ·), d := by
          symm
          exact sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (pow_pos hkpos 2) h)
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
          intro d hd
          obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
          refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
          rw [show 4*y^2 = k^2*(4*a^2) by rw [hk]; ring]
          exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hc).1
    rw [hb] at h
    calc
      b*(2*y^2) = (2*a^2)*(k^2*b) := by rw [hk]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have h₂ := even_iff_two_dvd.mp he
  refine ⟨scale 2 31 h₂ ?_, fun h₃ => scale 6 403 ?_ ?_, fun h₅ => scale 10 961 ?_ ?_⟩
  · rw [show 4*2^2 = 2^4 by decide, sigma_one_apply_prime_pow Nat.prime_two]
    decide
  · exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h₂ h₃
  · rw [show 4*6^2 = 2^4*3^2 by decide, isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_three]
    decide
  · exact (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h₂ h₅
  · rw [show 4*10^2 = 2^4*5^2 by decide, isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide

/-- Test the Pell orbit using a period modulo a multiple of the trial modulus.
The predicate may look at both coordinates. -/
private lemma period70 (d n : ℕ) (hn : 0 < n) (test : ℕ → ℕ → Bool)
    (cert : let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
              (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
            (f n).1 % d = 1 % d ∧ (f n).2 % d = 0 ∧
              ∀ i : Fin n, test ((f i).1 % d) ((f i).2 % d) = true)
    {s y : ℕ} (h : s^2 = 2*y^2+1) : test (s%d) (y%d) = true := by
  let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
    (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
  obtain ⟨m, hm, -⟩ := pell_form h
  have hstep (k : ℕ) : (f (n+k)).1 ≡ (f k).1 [MOD d] ∧ (f (n+k)).2 ≡ (f k).2 [MOD d] := by
    induction k with
    | zero => exact ⟨cert.1, cert.2.1⟩
    | succ k ih =>
      exact ⟨(ih.1.mul_left 3).add (ih.2.mul_left 4), (ih.1.mul_left 2).add (ih.2.mul_left 3)⟩
  rw [show s = (f m).1 from congrArg Prod.fst hm, show y = (f m).2 from congrArg Prod.snd hm]
  clear hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < n
    · exact cert.2.2 ⟨m,hlt⟩
    have ht := hstep (m-n)
    rw [Nat.add_sub_of_le (le_of_not_gt hlt)] at ht
    rw [ht.1, ht.2]
    exact ih _ (show m-n < m by omega)

private lemma first70 (p n : ℕ) (hn : 0 < n)
    (cert : let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
              (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
            (f n).1 % p = 1 % p ∧ (f n).2 % p = 0 ∧
              ∀ i : Fin n, decide (((f i).1%p)^2 % p ≠ 2%p) = true)
    {s y : ℕ} (h : s^2 = 2*y^2+1) (hy : 0 < y) : ¬p ∣ 2*y^2-1 := by
  intro hd
  have hn' := period70 p n hn (fun u _ => decide (u^2%p ≠ 2%p)) cert h
  have he : s^2 = (2*y^2-1)+2 := by have := pow_pos hy 2; omega
  apply of_decide_eq_true hn'
  rw [← Nat.pow_mod, he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]

private lemma second70 (p n : ℕ) (hn : 0 < n)
    (cert : let f := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
              (fun _ a => (3*a.1+4*a.2,2*a.1+3*a.2))
            (f n).1 % (15*p) = 1 % (15*p) ∧ (f n).2 % (15*p) = 0 ∧
              ∀ i : Fin n, decide (((f i).1%(15*p))%p ≠ 0 ∨ ((f i).2%(15*p))%3 = 0 ∨
                ((f i).2%(15*p))%5 = 0) = true)
    {s y : ℕ} (h : s^2 = 2*y^2+1) (h3 : ¬3 ∣ y) (h5 : ¬5 ∣ y) : ¬p ∣ s := by
  have ht := period70 (15*p) n hn (fun u v => decide (u%p ≠ 0 ∨ v%3 = 0 ∨ v%5 = 0)) cert h
  have hx := of_decide_eq_true ht
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p 15),
    Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by decide : 3 ∣ 15) p),
    Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by decide : 5 ∣ 15) p)] at hx
  exact fun hd => hx.elim (· (Nat.mod_eq_zero_of_dvd hd)) (fun h' => h'.elim
    (fun h => h3 (Nat.dvd_of_mod_eq_zero h)) (fun h => h5 (Nat.dvd_of_mod_eq_zero h)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma left_filter70 {s y : ℕ} (h : s^2 = 2*y^2+1) (hy : 0 < y) :
    ∀ p ∈ (2*y^2-1).primeFactors, p ∉ ([17,73,89,97,113,137,193,233,241,257,281,337] : List ℕ) := by
  intro p hp bad
  have hd := Nat.dvd_of_mem_primeFactors hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact first70 17 8 (by decide) (by decide +kernel) h hy hd
  · exact first70 73 36 (by decide) (by decide +kernel) h hy hd
  · exact first70 89 44 (by decide) (by decide +kernel) h hy hd
  · exact first70 97 48 (by decide) (by decide +kernel) h hy hd
  · exact first70 113 28 (by decide) (by decide +kernel) h hy hd
  · exact first70 137 34 (by decide) (by decide +kernel) h hy hd
  · exact first70 193 96 (by decide) (by decide +kernel) h hy hd
  · exact first70 233 116 (by decide) (by decide +kernel) h hy hd
  · exact first70 241 40 (by decide) (by decide +kernel) h hy hd
  · exact first70 257 64 (by decide) (by decide +kernel) h hy hd
  · exact first70 281 140 (by decide) (by decide +kernel) h hy hd
  · exact first70 337 28 (by decide) (by decide +kernel) h hy hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma right_filter70 {s y : ℕ} (h : s^2 = 2*y^2+1) (h3 : ¬3 ∣ y) (h5 : ¬5 ∣ y) :
    ∀ p ∈ (s^2).primeFactors, p ∉ ([11,17,41,73,83,97,107,131,137,179,193,241,251,257,313,353] : List ℕ) := by
  intro p hp bad
  have hd := (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact second70 11 12 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 17 24 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 41 60 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 73 36 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 83 84 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 97 48 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 107 108 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 131 132 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 137 204 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 179 36 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 193 96 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 241 120 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 251 84 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 257 192 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 313 156 (by decide) (by decide +kernel) h h3 h5 hd
  · exact second70 353 132 (by decide) (by decide +kernel) h h3 h5 hd

/-- Exchange every prime outside the trial list for a missing smaller candidate.
This is the reciprocal version of our comparison for A067843 (#268401). -/
private lemma compare70 {m D b : ℕ} (s : Finset ℕ) (hm : 0 < m) (hD : 1 < D)
    (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ m.primeFactors, p ∉ s → D ≤ p)
    (hk : m.primeFactors.card ≤ s.card)
    (hc : 100 * (∏ p ∈ s, p) < b * (∏ p ∈ s, (p-1))) :
    100 * sigma 1 m < b * m := by
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hcD : 1 ≤ w D := by
    rw [show w D = (D:ℚ)/(D-1:ℕ) from rfl, one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  let t := m.primeFactors
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    change t.card ≤ s.card at hk
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ ∏ p ∈ s, w p := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ ∏ _p ∈ s \ t, w D := by simpa only [prod_const] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k
  unfold w at hprod
  rw [prod_div_distrib, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_prod, ← Nat.cast_prod] at hprod
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hh := (div_le_div_iff₀ (by exact_mod_cast ht0) (by exact_mod_cast hs0)).mp hprod
  have hnat : (∏ p ∈ t, p)*(∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, p)*(∏ p ∈ t, (p-1)) := by
    exact_mod_cast hh
  have hlt : 100*(∏ p ∈ t, p) < b*(∏ p ∈ t, (p-1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ s, (p-1))
    nlinarith only [hnat, Nat.mul_lt_mul_of_pos_right hc ht0]
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ t, (p-1))
  have h := euler70 hm
  unfold t at *
  nlinarith only [h, Nat.mul_lt_mul_of_pos_left hlt hm]

/-- One gcd does all the trial divisions. The list may include composites. -/
private lemma trial70 {m : ℕ} (hm : 0 < m) (D b k r : ℕ) (excepts ds : List ℕ)
    (hr : ∀ p ∈ m.primeFactors, p%8 = 1 ∨ p%8 = r)
    (he : ∀ p ∈ m.primeFactors, p ∉ excepts)
    (hk : m.primeFactors.card ≤ k) (hD : 1 < D) (hd : ∀ d ∈ ds, Nat.Prime d)
    (hc : let l := (List.range D).filter fun q => 1 < q && (q%8 == 1 || q%8 == r) &&
            (q.gcd ds.prod == 1 || ds.contains q) && !(excepts.contains q)
          k ≤ l.length ∧ 100*l.prod < b*(l.map (fun q => q-1)).prod) :
    100 * sigma 1 m < b * m := by
  let l := (List.range D).filter fun q => 1 < q && (q%8 == 1 || q%8 == r) &&
    (q.gcd ds.prod == 1 || ds.contains q) && !(excepts.contains q)
  have hn : l.Nodup := List.nodup_range.filter _
  apply compare70 l.toFinset hm hD
  · intro p hp
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hp)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨hh.2.1.1.1, (List.mem_range.mp hh.1).le⟩
  · intro p hp hn'
    by_contra! hlt
    apply hn'
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨⟨⟨hpr.one_lt, hr p hp⟩, ?_⟩, fun hh => he p hp (List.contains_iff_mem.mp hh)⟩
    by_cases hs : p ∈ ds
    · exact Or.inr hs
    left
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d hmem
    apply hpr.coprime_iff_not_dvd.mpr
    intro hdiv
    exact hs (((Nat.prime_dvd_prime_iff_eq hpr (hd d hmem)).mp hdiv).symm ▸ hmem)
  · rw [List.toFinset_card_of_nodup hn]
    exact hk.trans hc.1
  · rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3600000 in
private lemma many70 {s y : ℕ} (h : s^2 = 2*y^2+1) (hy : 470 < 2*y^2)
    (he : sigma 1 (2*y^2-1) + sigma 1 (s^2) = sigma 1 (4*y^2)) :
    let k := max (2*y^2-1).primeFactors.card (s^2).primeFactors.card
    (3 ∣ y ∨ 5 ∣ y → 709 < k) ∧ (¬3 ∣ y → ¬5 ∣ y → 262 < k) := by
  intro k
  have hy0 : 0 < y := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hy
  have hh := center70 hy0 (pell_y_even h)
  have hr := residue70 h hy0
  have ha : 0 < 2*y^2-1 := by omega
  have hb : 0 < s^2 := by omega
  constructor
  · intro hc
    by_contra! ht
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
    have hx := trial70 ha 12288 183 709 7 _
      [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
      hr.1 (left_filter70 h hy0) h₁ (by decide) (by decide +kernel) (by decide +kernel)
    have hz := trial70 hb 12288 295 709 3 []
      [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
      hr.2 (by simp) h₂ (by decide) (by decide +kernel) (by decide +kernel)
    rcases hc with hc|hc
    · have := hh.2.1 hc; omega
    · have := hh.2.2 hc; omega
  · intro h3 h5
    by_contra! ht
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
    have hx := trial70 ha 4096 172 262 7 _
      [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
      hr.1 (left_filter70 h hy0) h₁ (by decide) (by decide +kernel) (by decide +kernel)
    have hz := trial70 hb 4096 212 262 3 _
      [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
      hr.2 (right_filter70 h h3 h5) h₂ (by decide) (by decide +kernel) (by decide +kernel)
    have := hh.1
    omega

/-- In either pair of residue classes the i-th eligible prime is at least 3i. -/
private lemma large70 (r : ℕ) (hr : r=3 ∨ r=7) (t : Finset ℕ)
    (hf : ∀ p ∈ t, 1 < p ∧ (p%8=1 ∨ p%8=r)) :
    3^t.card * t.card.factorial ≤ ∏ p ∈ t, p := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with he|hn
    · simp [he]
    let p := t.max' hn
    have hp : p ∈ t := max'_mem _ _
    have hk : t.card ≤ (range (p/3)).card := by
      apply card_le_card_of_injOn (fun x => if x%8=1 then 2*(x/8)-1 else 2*(x/8))
      · intro x hx
        have := hf x hx
        have hxp : x ≤ p := le_max' _ _ hx
        apply mem_range.mpr
        dsimp only
        split <;> omega
      · intro x hx y hy he
        have hx' := hf x hx
        have hy' := hf y hy
        dsimp only at he
        split at he <;> split at he <;> omega
    rw [card_range] at hk
    have hrec := ih (t.erase p) (erase_ssubset hp) (fun x hx => hf x (erase_subset _ _ hx))
    have hc : t.card = (t.erase p).card+1 := by rw [card_erase_of_mem hp]; have := card_pos.mpr hn; omega
    rw [← mul_prod_erase _ _ hp, hc, Nat.factorial_succ, pow_succ]
    calc
      _ = (3*((t.erase p).card+1))*(3^(t.erase p).card*(t.erase p).card.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) hrec

private lemma size70 {a : ℕ} (ha : 0 < a) (r : ℕ) (hr : r=3 ∨ r=7)
    (hf : ∀ p ∈ a.primeFactors, p%8=1 ∨ p%8=r) :
    3^a.primeFactors.card * a.primeFactors.card.factorial ≤ a := by
  apply (large70 r hr _ (fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_lt,hf p hp⟩)).trans
  apply le_trans _ (Nat.prod_factorization_pow_eq_self ha.ne').le
  refine prod_le_prod' (fun p hp => Nat.le_self_pow ?_ _)
  exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])

set_option maxRecDepth 4096 in
private lemma index70 {s y m K L : ℕ} (h : s^2 = 2*y^2+1) (hy : 470 < 2*y^2)
    (hm : y ≤ 6^m) (hk : K ≤ max (2*y^2-1).primeFactors.card (s^2).primeFactors.card)
    (hc : 3*(6^L)^2 < 3^K*K.factorial) : L < m := by
  have hpos : 0 < y := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hy
  obtain ⟨hl,hr⟩ := residue70 h hpos
  have hb : 3^K*K.factorial ≤ s^2 := by
    rcases le_max_iff.mp hk with h₁|h₂
    · have hx := size70 (a := 2*y^2-1) (by omega) 7 (Or.inr rfl) hl
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) h₁)
        (Nat.factorial_le h₁)).trans (hx.trans (by omega))
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) h₂)
        (Nat.factorial_le h₂)).trans (size70 (by omega) 3 (Or.inl rfl) hr)
  by_contra! hm'
  have hy' := Nat.pow_le_pow_left (hm.trans (Nat.pow_le_pow_right (by decide) hm')) 2
  omega

/-- The Pell indices where the middle argument contains 144 or 400. -/
def H1 : Prop := ∀ m : ℕ, 1321 < m →
  let a := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
    (fun _ z => (3*z.1+4*z.2,2*z.1+3*z.2)) m
  let n := 2*a.2^2
  (3 ∣ a.2 ∨ 5 ∣ a.2) → 4 ≤ (n-1).primeFactors.card →
  709 < max (n-1).primeFactors.card (a.1^2).primeFactors.card →
  sigma 1 (n-1) + sigma 1 (a.1^2) ≠ sigma 1 (2*n)

/-- The other indices, with the additional right-hand sieve. -/
def H2 : Prop := ∀ m : ℕ, 416 < m →
  let a := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
    (fun _ z => (3*z.1+4*z.2,2*z.1+3*z.2)) m
  let n := 2*a.2^2
  ¬3 ∣ a.2 → ¬5 ∣ a.2 → 4 ≤ (n-1).primeFactors.card →
  262 < max (n-1).primeFactors.card (a.1^2).primeFactors.card →
  sigma 1 (n-1) + sigma 1 (a.1^2) ≠ sigma 1 (2*n)

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a067730_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ y s hy ha h he
  obtain ⟨m, hm, hsize⟩ := pell_form h
  obtain ⟨hb, hc⟩ := many70 h hy he
  rw [show 4*y^2 = 2*(2*y^2) by ring] at he
  by_cases hdiv : 3 ∣ y ∨ 5 ∣ y
  · have hi := index70 (L := 1321) h hy hsize (hb hdiv) (by decide +kernel)
    have ht := h₁ m hi
    rw [← hm] at ht
    exact ht hdiv ha (hb hdiv) he
  · push Not at hdiv
    have hk := hc hdiv.1 hdiv.2
    have hi := index70 (L := 416) h hy hsize hk (by decide +kernel)
    have ht := h₂ m hi
    rw [← hm] at ht
    exact ht hdiv.1 hdiv.2 ha hk he

end OMA.R_oeis_a067730_R1_H1_R1_H1_R1_H1_R1

