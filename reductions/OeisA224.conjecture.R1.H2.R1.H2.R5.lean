import OMAReductions.R_OeisA224_conjecture_R1_H2_R1
import Mathlib

/-!
Bounded primitive Pell coordinates for the square-count conjecture, OEIS A000224.
Credit: @ECqwq with Codex. The prime-power recurrence and its closed form
below are by @HudZah, copied from the merged #1064. The imported CRT and
small-support reductions are also @HudZah's work. The separated-scale height
uses our product argument from #260911; the support packing uses #262660.

For a quotient k, the depth h of the prime-power scales satisfies 2^h < k.
The resulting height depends on k alone. Extracting the content d from
(n, 2a(n)-1) leaves two coprime odd coordinates, with d^2 dividing k-4.
For any positive Pell unit u+v sqrt(k), every point is reached by repeatedly
applying the unit matrix from a unique seed with 0<b<u and a^2<k*u^2.
After m steps, u^m*b is at most the second coordinate. H1 and H2 therefore
exclude finitely many explicitly enumerable Pell points for each fixed k.
The exclusions over all nonsquare k remain open.

Source: https://oeis.org/A000224
Source: https://github.com/lefttosolve2/open-math-agents/pull/1064
Source: https://github.com/lefttosolve2/open-math-agents/pull/260911
Source: https://github.com/lefttosolve2/open-math-agents/pull/262660
-/

open Finset OeisA224
namespace OMA.RoughSquares

theorem count_step (p e : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    a (p^(e+2)) = a (p^e) + (p^(e+1)*(p-1))/2 := by
  classical
  let residues (n : ℕ) : Finset ℕ :=
    (Finset.range n).image (fun k => k^2 % n)

  have mem_res {n r : ℕ} (hn : 0 < n) :
      r ∈ residues n ↔ ∃ k : ℕ, k^2 % n = r := by
    constructor
    · intro hr
      obtain ⟨k, _, h⟩ := Finset.mem_image.mp hr
      exact ⟨k, h⟩
    · rintro ⟨k, rfl⟩
      exact Finset.mem_image.mpr ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), (Nat.pow_mod ..).symm⟩

  let unitSq (n : ℕ) [NeZero n] : Finset ℕ := by
    classical
    exact Finset.univ.image (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
      (u.val.val).val)

  have mem_unitSq {n x : ℕ} [NeZero n] :
      x ∈ unitSq n ↔ ∃ u : (ZMod n)ˣ, ((u : ZMod n)^2).val = x := by
    classical
    constructor
    · intro hx
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv⟩ := u.property
      exact ⟨v, by simpa [← hv] using hu⟩
    · rintro ⟨u, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨u ^ 2, u, rfl⟩, Finset.mem_univ _, rfl⟩

  have unitSq_card (n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] (hn : 2 < n) :
      (unitSq n).card = n.totient / 2 := by
    classical
    unfold unitSq
    have hi : Function.Injective (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
        u.val.val.val) := fun _ _ h => Subtype.ext (Units.ext (ZMod.val_injective n h))
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.gcd_eq_right (even_iff_two_dvd.mp (Nat.totient_even hn))]

  let N := p^(e+2)
  have hp0 := hp.pos
  have hn0 : 0 < N := pow_pos hp0 _
  have : NeZero N := ⟨hn0.ne'⟩
  have : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hne (e+2)
  have fact (u : ℕ) : (p*u)^2 % N = p^2 * (u^2 % p^e) := by
    rw [show N = p^2*p^e by dsimp [N]; ring, mul_pow, Nat.mul_mod_mul_left]
  let M := (residues (p^e)).image (fun t => p^2*t)
  have split : residues N = M ∪ unitSq N := by
    ext r
    constructor
    · intro hr
      obtain ⟨k, rfl⟩ := (mem_res hn0).mp hr
      by_cases hpk : p ∣ k
      · obtain ⟨u, rfl⟩ := hpk
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u^2 % p^e, (mem_res (pow_pos hp0 _)).mpr ⟨u, rfl⟩, (fact u).symm⟩)
      · have hu : IsUnit (k : ZMod N) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hpk
        apply Finset.mem_union_right
        apply mem_unitSq.mpr
        exact ⟨hu.unit, by rw [IsUnit.unit_spec, ← Nat.cast_pow, ZMod.val_natCast]⟩
    · intro hr
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨u, rfl⟩ := (mem_res (pow_pos hp0 _)).mp ht
        exact (mem_res hn0).mpr ⟨p*u, fact u⟩
      · obtain ⟨u, rfl⟩ := mem_unitSq.mp hr
        exact (mem_res hn0).mpr ⟨u.val.val, by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
  have disj : Disjoint M (unitSq N) := by
    apply Finset.disjoint_left.mpr
    rintro r hr hunit
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨u, hu⟩ := mem_unitSq.mp hunit
    have hU : IsUnit (((p^2*t : ℕ) : ZMod N)) := by
      rw [← hu, ZMod.natCast_zmod_val]
      exact u.isUnit.pow 2
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (show 0 < e+2 by omega)).mp hU
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have high : 2 < N := lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hne))
    (Nat.le_pow (by omega : 0 < e+2))
  have hcnt : (unitSq N).card = _ := unitSq_card N high
  have hcard : (residues (p^e)).card = a (p^e) := by rw [a, if_neg (pow_ne_zero _ hp.ne_zero)]
  change a N = _
  rw [a, if_neg hn0.ne']
  change (residues N).card = _
  rw [split, Finset.card_union_of_disjoint disj, hcnt]
  dsimp only [M]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2) h), hcard]
  dsimp only [N]
  rw [Nat.totient_prime_pow_succ hp]

private theorem prime_count {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : a p = p / 2 + 1 := by
  rw [OMA.R_OeisA224_conjecture_R1.card_squares_prime p hp hodd]
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hodd)
  omega

theorem count_formula (p : ℕ) (hp : p.Prime) (po : Odd p) (e : ℕ) :
    2*(p+1)*(a (p^e)-1) + (if Even e then p else 1) = p^(e+1) := by
  have hne : p ≠ 2 := by rintro rfl; norm_num at po
  induction e using Nat.twoStepInduction with
  | zero => simp [a_1]
  | one =>
    simp only [pow_one, prime_count hp hne, Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := po
    have hhalf : p/2 = k := by omega
    rw [hhalf, hk]
    simp
    ring
  | more e ih _ =>
    let x := p^(e+1)
    let q := x*(p-1)/2
    have hdouble : 2*q = x*(p-1) := by
      apply Nat.mul_div_cancel'
      apply dvd_mul_of_dvd_right
      have hh := Nat.odd_iff.mp po
      omega
    have ha : 1 ≤ a (p^e) := by
      rw [a, if_neg (pow_ne_zero _ hp.ne_zero), Finset.one_le_card]
      exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos e), by simp⟩⟩
    have hadd : a (p^(e+2)) - 1 = (a (p^e) - 1) + q := by
      rw [count_step p e hp hne]
      change a (p^e) + q - 1 = _
      omega
    have ev : Even (e+2) ↔ Even e := by simp only [Nat.even_iff]; omega
    rw [hadd, if_congr ev rfl rfl]
    calc
      _ = (2*(p+1)*(a (p^e)-1) + (if Even e then p else 1)) + (p+1)*(2*q) := by ring
      _ = x + (p+1)*(x*(p-1)) := by rw [ih, hdouble]
      _ = p^((e+2)+1) := by
        rw [show e+2+1 = (e+1)+2 by omega, pow_add]
        change x + (p+1)*(x*(p-1)) = x*p^2
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        rw [hj]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

theorem cleared (p e : ℕ) (hp : p.Prime) (hpo : Odd p) :
    2*(p+1)*a (p^e) = p*p^e + (if Even e then p+2 else 2*p+1) := by
  have h := count_formula p hp hpo e
  have ha : 1 ≤ a (p^e) := by
    rw [a, if_neg (pow_ne_zero _ hp.ne_zero), Finset.one_le_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos e), by simp⟩⟩
  have restore := congrArg (fun x => 2*(p+1)*x) (Nat.sub_add_cancel ha)
  by_cases hEven : Even e <;> simp only [hEven, if_true, if_false, pow_succ] at * <;> nlinarith only [h, restore]


end OMA.RoughSquares

namespace OrdowskiSquarefreeHeight
theorem cubic_formula (C t P : ℕ) :
    (fun x : ℕ => C*x^3)^[t] P=C^((3^t-1)/2)*P^(3^t) := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    have odd : Odd ((3:ℕ)^t) := (by decide : Odd (3:ℕ)).pow
    obtain ⟨v,hv⟩ := odd
    have ex : (3^(t+1)-1)/2=(3^t-1)/2+3^t := by rw [pow_succ]; omega
    rw [Function.iterate_succ_apply,ih,ex,pow_add,mul_pow,←pow_mul,pow_succ']
    ring


end OrdowskiSquarefreeHeight

/- Ordered denominator products sharpen the fixed-support proof in #9720. -/
open Finset Function OeisA224
namespace OrdowskiProductBand

private theorem base_bounds {p e r : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 0 < e) (hc : r ≤ p) :
    r*p^e ≤ 2*(r+1)*a (p^e) ∧ 2*r*a (p^e) ≤ (r+1)*p^e := by
  have eqn := OMA.RoughSquares.cleared p e hp ho
  have ck : (if Even e then p+2 else 2*p+1) ≤ 2*p+1 := by
    split <;> have := hp.one_lt <;> omega
  have pn : p ≤ p^e := Nat.le_pow he
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := p+1) _ (by omega)
    have hmul := Nat.mul_le_mul_right (p^e) hc
    nlinarith only [congrArg (fun x => (r+1)*x) eqn, hmul,
      Nat.zero_le ((r+1)*(if Even e then p+2 else 2*p+1))]
  · apply Nat.le_of_mul_le_mul_left (c := p+1) _ (by omega)
    have small := Nat.mul_le_mul_left r ck
    have h1 := Nat.mul_le_mul_left r pn
    have h2 := Nat.mul_le_mul_right (p+1) (hc.trans pn)
    nlinarith only [congrArg (fun x => r*x) eqn, small, h1, h2]

private theorem impossible_square {n a t k : ℕ} (ha : 0 < a)
    (hk : t^2=k) (kbig : 4<k) (ksmall : k<4*n+5)
    (eqn : n^2 = a*(a-1)*k+1) : False := by
  have ha' : a-1+1=a := Nat.sub_add_cancel ha
  have id : (t*(2*(a-1)+1))^2 + 4 = (2*n)^2+k := by
    rw [mul_pow, hk]
    nlinarith only [eqn,congrArg (fun x => x*(a-1)*k) ha']
  rcases le_or_gt (t*(2*(a-1)+1)) (2*n) with h|h
  · nlinarith only [id,kbig,Nat.pow_le_pow_left h 2]
  · have := Nat.pow_le_pow_left (show 2*n+1 ≤ t*(2*(a-1)+1) by omega) 2
    nlinarith only [id,ksmall,this]



private theorem prod_counts (n : ℕ) (hz : n ≠ 0) :
    a n = ∏ p ∈ n.primeFactors, a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ OeisA224.a_1 hz
  intro x y hc
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by simpa using hc
    simp [hy,OeisA224.a_1]
  by_cases hy : y = 0
  · subst y
    have hx1 : x = 1 := by simpa using hc
    simp [hx1,OeisA224.a_1]
  exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

private theorem product_bounds {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ p ∈ s, 3/2 ≤ f p ∧ f p ≤ 3) :
    (3/2 : ℚ)^s.card ≤ ∏ p ∈ s, f p ∧ ∏ p ∈ s, f p ≤ (3 : ℚ)^s.card := by
  have hf0 (p : α) (hp : p ∈ s) : 0 ≤ f p :=
    (by norm_num : (0 : ℚ) ≤ 3/2).trans (hf p hp).1
  constructor
  · simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0 : ℚ) ≤ 3/2)
        (fun p hp => (hf p hp).1))
  · simpa only [Finset.prod_const] using Finset.prod_le_prod hf0 (fun p hp => (hf p hp).2)

private theorem product_approx {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℚ) (ε : ℚ)
    (he : 0 ≤ ε) (hf : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 3)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 3)
    (hfg : ∀ p ∈ s, |f p - g p| ≤ ε) :
    |(∏ p ∈ s, f p) - ∏ p ∈ s, g p| ≤ (6 : ℚ)^s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert p s hp ih =>
    have sf (q : α) (hq : q ∈ s) := hf q (mem_insert_of_mem hq)
    have sg (q : α) (hq : q ∈ s) := hg q (mem_insert_of_mem hq)
    have pd := ih sf sg (fun q hq => hfg q (mem_insert_of_mem hq))
    let F := ∏ q ∈ s, f q
    let G := ∏ q ∈ s, g q
    have hf' := hf p (by simp)
    have g0 : 0 ≤ G := Finset.prod_nonneg (fun q hq => (sg q hq).1)
    have g3 : G ≤ (3 : ℚ)^s.card := by
      simpa only [Finset.prod_const] using
        Finset.prod_le_prod (fun q hq => (sg q hq).1) (fun q hq => (sg q hq).2)
    have g6 : G ≤ (6 : ℚ)^s.card := g3.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    simp only [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ]
    change |f p * F - g p * G| ≤ (6 : ℚ)^s.card * 6 * ε
    rw [show f p * F - g p * G = f p * (F-G) + (f p-g p) * G by ring]
    calc
      _ ≤ f p * |F-G| + |f p-g p| * G := by
        simpa only [abs_mul, abs_of_nonneg hf'.1, abs_of_nonneg g0] using
          abs_add_le (f p * (F-G)) ((f p-g p) * G)
      _ ≤ 3 * (6 : ℚ)^s.card * ε + ε * (6 : ℚ)^s.card := by
        apply add_le_add
        · have := mul_le_mul hf'.2 pd (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 3)
          linarith only [this]
        · exact mul_le_mul (hfg p (by simp)) g6 g0 he
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ (6 : ℚ)^s.card by positivity) he]

private theorem atomic_ratios {p e B C : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 0 < e) (hB : 1 ≤ B) (hC : 0 < C)
    (prime_band : p ≤ B ∨ C < p) (power_band : p^e ≤ B ∨ C < p^e) :
    ∃ u v : ℕ, 0 < v ∧ v ≤ B ∧
      (3/2 : ℚ) ≤ (p^e : ℕ)/(a (p^e) : ℚ) ∧ (p^e : ℕ)/(a (p^e) : ℚ) ≤ 3 ∧
      (3/2 : ℚ) ≤ (u : ℚ)/v ∧ (u : ℚ)/v ≤ 3 ∧
      |(p^e : ℕ)/(a (p^e) : ℚ) - (u : ℚ)/v| ≤ 12/(C : ℚ) := by
  have p3 : 3 ≤ p := by
    have hn := hp.two_le
    obtain ⟨i, hi⟩ := ho
    omega
  let x := p^e
  let d := a x
  let c := if Even e then p+2 else 2*p+1
  have x0 : 0 < x := pow_pos hp.pos e
  have d1 : 2 ≤ d := OMA.R_OeisA224_conjecture_R1.two_le_a x
    (hp.two_le.trans (Nat.le_pow he))
  have cover : (2 : ℚ)*((p : ℚ)+1)*d = p*x+c := by
    exact_mod_cast OMA.RoughSquares.cleared p e hp ho
  have ppos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have dpos : 0 < (d:ℚ) := by exact_mod_cast (show 0 < d by omega)
  have cnonneg : 0 ≤ (c:ℚ) := by positivity
  have c3 : (c:ℚ) ≤ 3*p := by
    have : c ≤ 3*p := by dsimp [c]; split <;> omega
    exact_mod_cast this
  have p3' : 3 ≤ (p:ℚ) := by exact_mod_cast p3
  have x3d : (x:ℚ) ≤ 3*d := by
    have := (base_bounds hp ho he p3).1
    have h : (3:ℚ)*x ≤ 8*d := by exact_mod_cast this
    linarith
  have fbound : (3/2 : ℚ) ≤ (x:ℚ)/d ∧ (x:ℚ)/d ≤ 3 := by
    constructor
    · apply (le_div_iff₀ dpos).mpr
      have h : (6:ℚ)*d ≤ 4*x := by exact_mod_cast (base_bounds hp ho he p3).2
      linarith
    · exact (div_le_iff₀ dpos).mpr x3d
  have xpos : 0 < (x:ℚ) := by exact_mod_cast x0
  have Cpos : 0 < (C:ℚ) := by exact_mod_cast hC
  have one_error : |(x:ℚ)/d - 2*((p:ℚ)+1)/p| ≤ 9/(x:ℚ) := by
    have eq : (x:ℚ)/d - 2*((p:ℚ)+1)/p = -((c:ℚ)/p/d) := by
      field_simp
      linarith only [cover]
    rw [eq, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 3/(d:ℚ) := div_le_div_of_nonneg_right ((div_le_iff₀ ppos).mpr c3) dpos.le
      _ ≤ 9/(x:ℚ) := (div_le_div_iff₀ dpos xpos).mpr (by linarith only [x3d])
  rcases power_band with small | large
  · have dle : d ≤ x := by
      change a x ≤ x
      rw [a, if_neg x0.ne']
      exact Finset.card_image_le.trans_eq (Finset.card_range x)
    exact ⟨x, d, by omega, dle.trans small, fbound.1, fbound.2, fbound.1,
      fbound.2, by rw [sub_self, abs_zero]; positivity⟩
  · have short : 9/(x:ℚ) ≤ 9/(C:ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) Cpos
      exact_mod_cast large.le
    rcases prime_band with smallp | largep
    · refine ⟨2*(p+1), p, hp.pos, smallp, fbound.1, fbound.2, ?_, ?_, ?_⟩
      · push_cast
        apply (le_div_iff₀ ppos).mpr
        linarith only [ppos]
      · push_cast
        apply (div_le_iff₀ ppos).mpr
        linarith only [p3']
      · push_cast
        simpa only [x, d, Nat.cast_pow] using
          one_error.trans (short.trans (div_le_div_of_nonneg_right (show (9:ℚ) ≤ 12 by norm_num) Cpos.le))
    · refine ⟨2, 1, by decide, hB, fbound.1, fbound.2, by norm_num, by norm_num, ?_⟩
      norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one]
      have close_two : 2*((p:ℚ)+1)/p - 2 = 2/(p:ℚ) := by field_simp; ring
      rw [show (x:ℚ)/d - 2 = ((x:ℚ)/d - 2*((p:ℚ)+1)/p) +
        (2*((p:ℚ)+1)/p - 2) by ring]
      have small_two : 2/(p:ℚ) ≤ 2/(C:ℚ) := by
        apply div_le_div_of_nonneg_left (by norm_num) Cpos
        exact_mod_cast largep.le
      calc
        _ ≤ |(x:ℚ)/d - 2*((p:ℚ)+1)/p| + |2*((p:ℚ)+1)/p - 2| := abs_add_le _ _
        _ ≤ 9/(C:ℚ) + 2/(C:ℚ) := by
          rw [close_two, abs_of_nonneg (show 0 ≤ (2:ℚ)/p by positivity)]
          exact add_le_add (one_error.trans short) small_two
        _ ≤ _ := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) Cpos.le

private theorem nearby_square {k u v : ℕ} (hv : 0 < v)
    (h : |(k:ℚ) - ((u:ℚ)/v)^2| < 1/(v:ℚ)^2) : IsSquare k := by
  have vpos : 0 < (v:ℚ)^2 := by positivity
  have prod := (lt_div_iff₀ vpos).mp h
  rw [← abs_of_pos vpos, ← abs_mul, sub_mul, div_pow,
    div_mul_cancel₀ _ vpos.ne'] at prod
  have eq : k*v^2 = u^2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hgap : ((k:ℚ)*v^2)+1 ≤ (u:ℚ)^2 := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [prod, hgap, neg_le_abs ((k:ℚ)*v^2-(u:ℚ)^2)]
    · have hgap : (u:ℚ)^2+1 ≤ (k:ℚ)*v^2 := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [prod, hgap, le_abs_self ((k:ℚ)*v^2-(u:ℚ)^2)]
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(u:ℚ)/v, ?_⟩
  rw [← pow_two, div_pow, eq_div_iff vpos.ne']
  exact_mod_cast eq

private theorem quotient_estimate {n A k r C : ℕ} (hr : 3 ≤ r)
    (hn : C < n) (hc : 0 < C) (ha : 2 ≤ A)
    (hlo : (3/2 : ℚ)^r ≤ (n:ℚ)/A) (hhi : (n:ℚ)/A ≤ (3:ℚ)^r)
    (eqn : n^2 = A*(A-1)*k+1) :
    4 < k ∧ k ≤ 2*9^r ∧ |(k:ℚ)-((n:ℚ)/A)^2| ≤ (2*27^r)/(C:ℚ) := by
  have hA : 2 ≤ (A:ℚ) := by exact_mod_cast ha
  have Ap : 0 < (A:ℚ) := by positivity
  have Asq : 0 < (A:ℚ)^2 := by positivity
  have Cp : 0 < (C:ℚ) := by positivity
  have hk : 1 ≤ k := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2
    simp [show k=0 by omega] at eqn
    omega
  have k1 : 1 ≤ (k:ℚ) := by exact_mod_cast hk
  have heq : (n:ℚ)^2 = (A:ℚ)*((A:ℚ)-1)*k+1 := by
    have lifted := congrArg (fun x : ℕ => (x:ℚ)) eqn
    push_cast [Nat.cast_sub (show 1 ≤ A by omega)] at lifted
    exact lifted
  have ident : (k:ℚ)-((n:ℚ)/A)^2 = ((k:ℚ)*A-1)/(A:ℚ)^2 := by
    field_simp
    nlinarith only [heq]
  have num0 : 0 ≤ (k:ℚ)*A-1 := by
    nlinarith only [mul_le_mul_of_nonneg_right k1 Ap.le, hA]
  have kmin : 4 < k := by
    have base := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) hr
    have ratio : (2:ℚ) < (n:ℚ)/A := by
      have := base.trans hlo
      norm_num at this
      linarith
    have weight := mul_self_lt_mul_self (by norm_num : (0:ℚ) ≤ 2) ratio
    have tail : 0 ≤ (k:ℚ)-((n:ℚ)/A)^2 := by
      rw [ident]
      positivity
    exact_mod_cast (show (4:ℚ) < k by nlinarith only [weight, tail])
  have hnsq : ((n:ℚ)/A)^2 ≤ (9:ℚ)^r := calc
    _ ≤ ((3:ℚ)^r)^2 := pow_le_pow_left₀ (by positivity) hhi _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have half : (A:ℚ)^2/2 ≤ (A:ℚ)*((A:ℚ)-1) := by
    nlinarith only [mul_nonneg Ap.le (sub_nonneg.mpr hA)]
  have klow : (k:ℚ)/2 ≤ ((n:ℚ)/A)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ Asq).mpr
    nlinarith only [heq, mul_le_mul_of_nonneg_left half (show 0 ≤ (k:ℚ) by positivity)]
  have kup : (k:ℚ) ≤ 2*9^r := by linarith only [klow, hnsq]
  refine ⟨kmin, by exact_mod_cast kup, ?_⟩
  rw [ident, abs_of_nonneg (div_nonneg num0 Asq.le)]
  calc
    _ ≤ (k:ℚ)/A := by
      apply (div_le_iff₀ Asq).mpr
      rw [show (k:ℚ)/A * (A:ℚ)^2 = (k:ℚ)*A by field_simp]
      linarith
    _ ≤ (2*9^r)/(A:ℚ) := div_le_div_of_nonneg_right kup Ap.le
    _ ≤ _ := by
      have size : (C:ℚ) ≤ (3:ℚ)^r*A :=
        (show (C:ℚ) ≤ n by exact_mod_cast hn.le).trans ((div_le_iff₀ Ap).mp hhi)
      apply (div_le_div_iff₀ Ap Cp).mpr
      have hlim := mul_le_mul_of_nonneg_left size (show 0 ≤ (2:ℚ)*9^r by positivity)
      calc
        _ ≤ (2*9^r)*((3:ℚ)^r*A) := hlim
        _ = _ := by rw [← show ((9:ℚ)*3)^r = 27^r by norm_num]; rw [mul_pow]; ring

private theorem count_square_ge (n : ℕ) (hn : 0 < n) : n ≤ (a n)^2 := by
  by_contra! h
  let f (i : ℕ) := i^2
  have inj : Function.Injective f := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne he
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne he.symm
  have sub : ((range (a n+1)).image f) ⊆ (range n).image (fun k : ℕ => k^2 % n) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hle : i ≤ a n := Nat.le_of_lt_succ (mem_range.mp hi)
    have hisq := (Nat.pow_le_pow_left hle 2).trans_lt h
    have hin : i < n := (Nat.le_pow (by decide : 0 < 2)).trans_lt hisq
    exact mem_image.mpr ⟨i, mem_range.mpr hin, Nat.mod_eq_of_lt hisq⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at count
  have eq : ((range n).image (fun k : ℕ => k^2 % n)).card = a n := by
    rw [a, if_neg hn.ne']
  rw [eq] at count
  omega

private theorem ratio_bounds (n : ℕ) (hn : 0 < n) (ho : Odd n) :
    let r := n.primeFactors.card
    (3/2:ℚ)^r ≤ (n:ℚ)/a n ∧ (n:ℚ)/a n ≤ (3:ℚ)^r := by
  let f (p : ℕ) := ((p^(n.factorization p) : ℕ):ℚ)/a (p^(n.factorization p))
  have eq : (∏ p ∈ n.primeFactors, f p) = (n:ℚ)/a n := by
    simp only [f, Finset.prod_div_distrib, ← Nat.cast_prod]
    rw [← prod_counts n hn.ne', ← Nat.prod_primeFactors_pow_factorization hn.ne']
  rw [← eq]
  apply product_bounds
  intro p hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have po : Odd p := by
    by_contra! bad
    exact ho.not_two_dvd_nat ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp bad)).trans pd)
  obtain ⟨_, _, _, _, hlo, hhi, _⟩ :=
    atomic_ratios pp po (pp.factorization_pos_of_dvd hn.ne' pd) hn (by decide : 0 < 1)
      (Or.inl (Nat.le_of_dvd hn pd)) (Or.inl (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)))
  exact ⟨hlo, hhi⟩

/-- The quotient in any counterexample is a nonsquare below twice the modulus. -/
theorem counterexample_quotient (n : ℕ) (ho : Odd n) (hr : 3 ≤ n.primeFactors.card)
    (ht : n^2 ≡ 1 [MOD a n*(a n-1)]) :
    ∃ k : ℕ, 4 < k ∧ k ≤ 2*9^n.primeFactors.card ∧ k < 2*n ∧ ¬ IsSquare k ∧
      n^2 = a n*(a n-1)*k+1 := by
  have hn : 1 < n := by
    by_contra! h
    interval_cases n <;> simp at hr
  have npos : 0 < n := by omega
  have n2pos : 0 < n^2 := pow_pos npos _
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt n2pos)).mp ht.symm
  have eqn : n^2 = a n*(a n-1)*k+1 := by omega
  have ha := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  obtain ⟨lo, hi⟩ := ratio_bounds n npos ho
  obtain ⟨kbig, kbound, _⟩ := quotient_estimate hr hn Nat.one_pos ha lo hi eqn
  have doubled : (a n)^2 ≤ 2*(a n*(a n-1)) := by
    have hm := Nat.mul_le_mul_left (a n) (show a n ≤ 2*(a n-1) by omega)
    rw [pow_two, ← mul_left_comm (a n) 2 (a n-1)]
    exact hm
  have size := Nat.mul_le_mul_right k ((count_square_ge n npos).trans doubled)
  have kn : k < 2*n := by
    apply (Nat.mul_lt_mul_left npos).mp
    nlinarith only [size, eqn]
  refine ⟨k, kbig, kbound, kn, ?_, eqn⟩
  rintro ⟨t, he⟩
  exact impossible_square (by omega) (by simpa only [pow_two] using he.symm) kbig (by omega) eqn

theorem product_band (n P C : ℕ) (B : ℕ → ℕ) (ho : Odd n) (hr : 3 ≤ n.primeFactors.card)
    (hB : ∀ p∈n.primeFactors, 1≤B p) (prodB : (∏ p∈n.primeFactors,B p)≤P) (hC : C = 64*27^n.primeFactors.card*P^2)
    (hnC : C < n)
    (hsplit : ∀ p ∈ n.primeFactors,
      (p ≤ B p ∨ C < p) ∧ (p^(n.factorization p) ≤ B p ∨ C < p^(n.factorization p))) :
    ¬ n^2 ≡ 1 [MOD a n*(a n-1)] := by
  classical
  intro ht
  let r := n.primeFactors.card
  let s := n.primeFactors
  let X (p : ℕ) := p^(n.factorization p)
  let D (p : ℕ) := a (X p)
  have Ppos : 0<P := (Finset.prod_pos (fun p hp => hB p hp)).trans_le prodB
  have Cpos : 0 < C := by rw [hC]; positivity
  have Cp : 0 < (C:ℚ) := by exact_mod_cast Cpos
  have hn : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hA : 2 ≤ a n := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  obtain ⟨k, _, _, _, nonsquare, eqn⟩ := counterexample_quotient n ho hr ht
  have atoms (p : ℕ) (hp : p ∈ s) :
      ∃ u v : ℕ, 0 < v ∧ v ≤ B p ∧ (3/2:ℚ) ≤ (X p:ℚ)/D p ∧ (X p:ℚ)/D p ≤ 3 ∧
        (3/2:ℚ) ≤ (u:ℚ)/v ∧ (u:ℚ)/v ≤ 3 ∧ |(X p:ℚ)/D p - (u:ℚ)/v| ≤ 12/(C:ℚ) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have po : Odd p := by
      by_contra! bad
      exact ho.not_two_dvd_nat ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp bad)).trans pd)
    exact atomic_ratios pp po (pp.factorization_pos_of_dvd hn0 pd) (hB p hp) Cpos
      (hsplit p hp).1 (hsplit p hp).2
  choose u v hv vB flo fhi glo ghi diff using atoms
  let U := ∏ p ∈ s.attach, u p p.property
  let V := ∏ p ∈ s.attach, v p p.property
  let F (p : s) : ℚ := (X p:ℚ)/D p
  let G (p : s) : ℚ := (u p p.property:ℚ)/v p p.property
  have vpos : 0 < V := Finset.prod_pos fun p _ => hv p p.property
  have vbound : V≤P := by
    apply LE.le.trans _ prodB
    rw [← s.prod_attach B]
    exact Finset.prod_le_prod' (fun p _ => vB p p.property)
  have Feq : (∏ p ∈ s.attach, F p) = (n:ℚ)/a n := by
    rw [show (∏ p ∈ s.attach, F p) = ∏ p ∈ s, (X p:ℚ)/D p from Finset.prod_attach s (fun p => (X p:ℚ)/D p)]
    simp only [Finset.prod_div_distrib, ← Nat.cast_prod]
    rw [← prod_counts n hn0]
    congr 2
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have Geq : (∏ p ∈ s.attach, G p) = (U:ℚ)/V := by
    simp only [G, Finset.prod_div_distrib, ← Nat.cast_prod, U, V]
  have fbd : (3/2:ℚ)^r ≤ (n:ℚ)/a n ∧ (n:ℚ)/a n ≤ (3:ℚ)^r := by
    rw [← Feq]
    simpa only [Finset.card_attach] using
      product_bounds s.attach F (fun p _ => ⟨flo p p.property, fhi p p.property⟩)
  have gbd : (3/2:ℚ)^r ≤ (U:ℚ)/V ∧ (U:ℚ)/V ≤ (3:ℚ)^r := by
    rw [← Geq]
    simpa only [Finset.card_attach] using
      product_bounds s.attach G (fun p _ => ⟨glo p p.property, ghi p p.property⟩)
  have err : |(n:ℚ)/a n - (U:ℚ)/V| ≤ (6:ℚ)^r * (12/(C:ℚ)) := by
    rw [← Feq, ← Geq]
    simpa only [Finset.card_attach] using product_approx s.attach F G (12/(C:ℚ))
      (by positivity)
      (fun p _ => ⟨(by norm_num : (0:ℚ) ≤ 3/2).trans (flo p p.property), fhi p p.property⟩)
      (fun p _ => ⟨(by norm_num : (0:ℚ) ≤ 3/2).trans (glo p p.property), ghi p p.property⟩)
      (fun p _ => diff p p.property)
  obtain ⟨_, _, qerr⟩ := quotient_estimate (r := r) hr hnC Cpos hA fbd.1 fbd.2 eqn
  let f : ℚ := (n:ℚ)/a n
  let g : ℚ := (U:ℚ)/V
  have sum0 : 0 ≤ f+g := by positivity
  have sum_bd : f+g ≤ 2*(3:ℚ)^r := by linarith only [fbd.2, gbd.2]
  have square_err : |f^2-g^2| ≤ (24*27^r)/(C:ℚ) := by
    rw [show f^2-g^2=(f-g)*(f+g) by ring, abs_mul, abs_of_nonneg sum0]
    calc
      _ ≤ (6:ℚ)^r * (12/(C:ℚ)) * (2*(3:ℚ)^r) := by
        exact mul_le_mul err sum_bd sum0 (by positivity)
      _ = (24*18^r)/(C:ℚ) := by rw [← show ((6:ℚ)*3)^r = 18^r by norm_num, mul_pow]; ring
      _ ≤ _ := by gcongr; norm_num
  have err_total : |(k:ℚ)-g^2| ≤ (26*27^r)/(C:ℚ) := by
    rw [show (k:ℚ)-g^2=((k:ℚ)-f^2)+(f^2-g^2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add qerr square_err).trans (by ring_nf; rfl))
  have Ceq : (C:ℚ) = 64*(27:ℚ)^r*(P:ℚ)^2 := by
    exact_mod_cast hC
  have under_one : (26*27^r)/(C:ℚ) < 1/(V:ℚ)^2 := by
    apply (div_lt_div_iff₀ Cp (by positivity)).mpr
    have vb : (V:ℚ) ≤ (P:ℚ) := by exact_mod_cast vbound
    have vb2 := pow_le_pow_left₀ (show (0:ℚ) ≤ V by positivity) vb 2
    rw [Ceq, one_mul]
    calc
      _ ≤ (26*(27:ℚ)^r)*(P:ℚ)^2 := mul_le_mul_of_nonneg_left vb2 (by positivity)
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num : (26:ℚ)<64) (by positivity)) (by positivity)
  exact nonsquare (nearby_square vpos (err_total.trans_lt under_one))

private theorem known_prod_le (x : ℕ) (l : List ℕ) (pos : ∀ u∈l, 0<u) :
    (l.map (fun u : ℕ => if u<x then u else 1)).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun u h => pos u (by simp [h]))
    have ha := pos a (by simp)
    exact Nat.mul_le_mul (by dsimp; split <;> omega) hl

private theorem unknown_prod (x : ℕ) (l : List ℕ) (small : ∀ u∈l, x≤u) :
    (l.map (fun u : ℕ => if u<x then u else 1)).prod=1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have alo := small a (by simp)
    have rest := ih (fun u h => small u (by simp [h]))
    simp [not_lt_of_ge alo,rest]

theorem sorted_bound (K : ℕ) (pre tail : List ℕ)
    (sorted : tail.Pairwise (·≤·)) (pos : ∀ u∈pre++tail,0<u)
    (rule : ∀ x∈tail, x≤K*(((pre++tail).map (fun u : ℕ => if u<x then u else 1)).prod)^2) :
    (pre++tail).prod≤(fun P : ℕ => K*P^3)^[tail.length] pre.prod := by
  induction tail generalizing pre with
  | nil => simp
  | cons x l ih =>
    have hx := rule x (by simp)
    have low := List.pairwise_cons.mp sorted
    have trivialTail := unknown_prod x (x::l) (by simpa using low.1)
    rw [List.map_append,List.prod_append,trivialTail,mul_one] at hx
    have knownLe := known_prod_le x pre (fun u h => pos u (List.mem_append_left _ h))
    have size := hx.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left knownLe 2))
    have pr : (pre++[x]).prod≤K*pre.prod^3 := by
      simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      nlinarith only [Nat.mul_le_mul_left pre.prod size]
    have rest := ih (pre++[x]) low.2 (by simpa [List.append_assoc] using pos) (by
      intro y hy
      simpa [List.append_assoc] using rule y (List.mem_cons_of_mem _ hy))
    have mono : Monotone (fun P : ℕ => K*P^3) := fun _ _ h =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    rw [List.length_cons,Function.iterate_succ_apply]
    have combined := rest.trans ((mono.iterate l.length) pr)
    simpa only [List.append_assoc,List.singleton_append] using combined

end OrdowskiProductBand

/- Successive denominator bounds at the distinct prime and prime-power scales. -/
namespace OrdowskiProductBand
open OeisA224

private theorem block_product (xs : List ℕ) (block : ℕ → List ℕ) (f : ℕ → ℕ) :
    ((xs.flatMap block).map f).prod=
    (xs.map fun p => ((block p).map f).prod).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp [ih]

theorem height_product {n r : ℕ} (odd : Odd n) (hr : 3≤r) (card : n.primeFactors.card=r)
    (cong : n^2 ≡ 1 [MOD a n*(a n-1)]) :
    let t := ∑ p∈n.primeFactors, if n.factorization p=1 then 1 else 2
    n≤(64*27^r)^((3^t-1)/2) := by
  classical
  have nz : n≠0 := by rintro rfl; simp at odd
  let F := n.primeFactors
  let X (p : ℕ) := p^n.factorization p
  let block (p : ℕ) := if n.factorization p=1 then [p] else [p,X p]
  let L := F.toList.flatMap block
  let sorted := L.mergeSort (·≤·)
  let K := 64*27^r
  have perm : sorted.Perm L := List.mergeSort_perm _ _
  have memX (p : ℕ) : X p∈block p := by
    by_cases e : n.factorization p=1 <;> simp [X,block,e]
  have memP (p : ℕ) : p∈block p := by
    by_cases e : n.factorization p=1 <;> simp [block,e]
  have parts (p : ℕ) (hp : p∈F) {x : ℕ} (hx : x∈block p) : 0<x ∧ x≤n := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have xd : X p∣n := Nat.ordProj_dvd n p
    have eq : x=p ∨ x=X p := by
      by_cases e : n.factorization p=1
      · exact Or.inl (by simpa [block,e] using hx)
      · simpa [block,e] using hx
    rcases eq with rfl|rfl
    · exact ⟨pr.pos,Nat.le_of_dvd (Nat.pos_of_ne_zero nz) pd⟩
    · exact ⟨pow_pos pr.pos _,Nat.le_of_dvd (Nat.pos_of_ne_zero nz) xd⟩
  have full (x : ℕ) (hx : x∈sorted) : 0<x ∧ x≤n := by
    obtain ⟨p,mem,within⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hx)
    exact parts p (Finset.mem_toList.mp mem) within
  have rule (x : ℕ) (hx : x∈sorted) :
      x≤K*((sorted.map (fun u : ℕ => if u<x then u else 1)).prod)^2 := by
    let f (u : ℕ) := if u<x then u else 1
    let B (p : ℕ) := ((block p).map f).prod
    let P := (sorted.map f).prod
    let C := K*P^2
    change x≤C
    by_contra! big
    have prodB : (∏ p∈F,B p)=P := by
      rw [← F.prod_map_toList B]
      exact (block_product F.toList block f).symm.trans (perm.map f).prod_eq.symm
    have positive (p : ℕ) (hp : p∈F) : 0<B p := by
      apply List.prod_pos
      intro v h
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp h
      dsimp [f]; split
      · exact (parts p hp mem).1
      · decide
    have cover (p : ℕ) (hp : p∈F) (v : ℕ) (hv : v∈block p) : v≤B p ∨ C<v := by
      by_cases low : v<x
      · apply Or.inl
        apply Nat.le_of_dvd (positive p hp)
        apply List.dvd_prod
        exact List.mem_map.mpr ⟨v,hv,by simp [f,low]⟩
      · exact Or.inr (by omega)
    have upper := (full x hx).2
    exact product_band n P C B odd (by omega) positive prodB.le (by simp [C,K,card])
      (by omega) (fun p hp => ⟨cover p hp p (memP p),cover p hp (X p) (memX p)⟩) cong
  have valueBound : n ≤ sorted.prod := by
    rw [perm.prod_eq,←List.map_id (l:=L),block_product,Finset.prod_map_toList]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [List.map_id]
    exact Nat.le_of_dvd (List.prod_pos (fun v hv => (parts p hp hv).1)) (List.dvd_prod (memX p))
  have length : sorted.length=∑ p∈F, if n.factorization p=1 then 1 else 2 := by
    rw [perm.length_eq]
    change (F.toList.flatMap block).length=_
    rw [List.length_flatMap,Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro p _
    by_cases e : n.factorization p=1 <;> simp [block,e]
  have capped := sorted_bound K [] sorted (List.pairwise_mergeSort' (·≤·) L)
    (fun u h => (full u (by simpa using h)).1) (by simpa using rule)
  simp only [List.nil_append,List.prod_nil,OrdowskiSquarefreeHeight.cubic_formula,one_pow,mul_one,length] at capped
  exact valueBound.trans capped

end OrdowskiProductBand

/- Telescoping products for separated odd primes and the global square-count margin. -/
namespace OrdowskiSupport
open Finset OeisA224

private theorem packing_list (l : List ℕ) (J : ℕ) (ord : l.Pairwise (·<·))
    (valid : ∀ p∈l, Odd p ∧ J+1≤p) :
    J*(l.map (·+1)).prod^2 ≤ (J+2*l.length)*l.prod^2 := by
  induction l generalizing J with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨po,low⟩ := valid p (by simp)
    have sub := ih (J+2) tail (by
      intro q hq
      obtain ⟨qo,_⟩ := valid q (List.mem_cons_of_mem _ hq)
      have lt := first q hq
      exact ⟨qo,by obtain ⟨i,hi⟩ := po; obtain ⟨j,hj⟩ := qo; omega⟩)
    have loc : J*(p+1)^2 ≤ (J+2)*p^2 := by
      nlinarith only [Nat.mul_le_mul_right (2*p+1) low]
    have t := Nat.mul_le_mul loc sub
    apply Nat.le_of_mul_le_mul_right (c:=J+2) _ (by omega)
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    nlinarith only [t]

theorem packing (s : Finset ℕ) (J : ℕ) (valid : ∀ p∈s, Odd p ∧ J+1≤p) :
    J*(∏ p∈s,(p+1))^2 ≤ (J+2*s.card)*(∏ p∈s,p)^2 := by
  let l := s.sort (·≤·)
  have yes := packing_list l J s.sortedLT_sort.pairwise (fun p h => valid p ((Finset.mem_sort _).mp h))
  have eq (f : ℕ → ℕ) : (l.map f).prod=∏ p∈s,f p :=
    ((s.sort_perm_toList (·≤·)).map f).prod_eq.trans (Finset.prod_map_toList s f)
  have pe : l.prod=∏ p∈s,p := by simpa using eq id
  rwa [eq,pe,show l.length=s.card from Finset.length_sort _] at yes

private theorem prod_pos (l : List ℕ) (h : ∀ d∈l, 2≤d) : 0<l.prod := by
  induction l with
  | nil => decide
  | cons d ds ih =>
    exact Nat.mul_pos (by have := h d (by simp); omega)
      (ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem)))

private theorem prod_scaled (l : List ℕ) :
    (l.map (fun d => 2*d-1)).prod ≤ 2^l.length*l.prod := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simpa [pow_succ',mul_assoc,mul_comm,mul_left_comm] using
      Nat.mul_le_mul (Nat.sub_le (2*d) 1) ih

theorem product_margin (l : List ℕ) (h : ∀ d∈l, 2≤d) (len : 2≤l.length) :
    (l.map (fun d => 2*d-1)).prod ≤ 2^l.length*(l.prod-1) := by
  match l with
  | [] => simp at len
  | [a] => simp at len
  | a::b::ds =>
    have ap := h a (by simp)
    have bp := h b (by simp)
    have pp := prod_pos ds (fun d hh => h d (by simp [hh]))
    let ts := b::ds
    have tp : 2≤ts.prod := (Nat.mul_le_mul bp pp : 2*1≤b*ds.prod)
    have rest := prod_scaled ts
    have bound := Nat.mul_le_mul_left (2*a-1) rest
    change (2*a-1)*(ts.map (fun d => 2*d-1)).prod ≤ 2^(ts.length+1)*(a*ts.prod-1)
    rw [pow_succ']
    have mulpos : 1≤a*ts.prod := by have := Nat.mul_le_mul ap tp; omega
    have one : 1≤2*a := by omega
    have step : (2*a-1)*ts.prod ≤ 2*(a*ts.prod-1) := by
      zify [one,mulpos]
      nlinarith only [tp]
    exact bound.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left (2^ts.length) step)

theorem transfer {J K P H x y : ℕ} (pp : 0<P) (pr : x*P≤y*H)
    (pack : J*H^2≤K*P^2) : J*x^2≤K*y^2 := by
  apply Nat.le_of_mul_le_mul_right (c:=P^2) _ (pow_pos pp _)
  calc
    _ = J*(x*P)^2 := by ring
    _ ≤ J*(y*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pr _)
    _ = y^2*(J*H^2) := by ring
    _ ≤ y^2*(K*P^2) := Nat.mul_le_mul_left _ pack
    _ = _ := by ring

end OrdowskiSupport

/- Quotient bands separating multiplicity-one and repeated prime divisors. -/
namespace OrdowskiSupport
open Finset OeisA224

private theorem factors_count (n : ℕ) (nz : n ≠ 0) :
    a n = ∏ p∈n.primeFactors,a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ a_1 nz
  intro x y hc
  by_cases hx : x=0
  · subst x; have hy : y=1 := by simpa using hc
    simp [hy,a_1]
  by_cases hy : y=0
  · subst y; have hx : x=1 := by simpa using hc
    simp [hx,a_1]
  exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

private theorem atom {p e : ℕ} (pr : p.Prime) (odd : Odd p) (ep : 0<e) :
    2*a (p^e)*(if e=1 then p else 1) ≤ p^e*(if e=1 then p+1 else 1) ∧
    p^e*(if e≠1 then p else 1) ≤ (2*a (p^e)-1)*(if e≠1 then p+1 else 1) := by
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨i,h⟩ := odd; omega
  by_cases simple : e=1
  · subst e
    have val := OMA.R_OeisA224_conjecture_R1.card_squares_prime p pr (by omega)
    have parity := Nat.odd_iff.mp odd
    have eq : 2*a p=p+1 := by omega
    simp [eq,mul_comm]
  · simp only [ne_eq,simple,not_false_eq_true,if_true,if_false,mul_one]
    have he : 2≤e := by omega
    have count := OMA.RoughSquares.cleared p e pr odd
    have low : p+1≤(if Even e then p+2 else 2*p+1) := by split <;> omega
    have large := Nat.pow_le_pow_right pr.pos he
    have cap : (if Even e then p+2 else 2*p+1) < p^e := by
      split <;> nlinarith only [large,Nat.mul_le_mul_right p p3,p3]
    have pos := OMA.R_OeisA224_conjecture_R1.two_le_a _ (pr.two_le.trans (Nat.le_pow ep))
    constructor
    · by_contra! h
      have h2 := Nat.mul_le_mul_left (p+1) h.le
      nlinarith only [h2,count,cap]
    · zify [show 1≤2*a (p^e) by omega]
      nlinarith only [count,low]

theorem quotient_bands {n k U V : ℕ} (odd : Odd n) (rank : 2≤n.primeFactors.card)
    (u : 0<U) (v : 0<V)
    (small : ∀ p∈n.primeFactors,n.factorization p=1 → U+1≤p)
    (repeated : ∀ p∈n.primeFactors,n.factorization p≠1 → V+1≤p)
    (E : n^2=a n*(a n-1)*k+1) :
    let r := n.primeFactors.card
    let s := (n.primeFactors.filter (fun p => n.factorization p=1)).card
    let t := (n.primeFactors.filter (fun p => n.factorization p≠1)).card
    U*4^r < (U+2*s)*k ∧ V*k < (V+2*t)*4^r := by
  let S := n.primeFactors
  let X (p : ℕ) := p^(n.factorization p)
  let Y (p : ℕ) := a (X p)
  let I := S.filter (fun p => n.factorization p=1)
  let R := S.filter (fun p => n.factorization p≠1)
  have hn : 1<n := by by_contra! low; interval_cases n <;> simp at rank
  have pp (p : ℕ) (h : p∈S) := Nat.prime_of_mem_primeFactors h
  have po (p : ℕ) (h : p∈S) := Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors h)
  have ep (p : ℕ) (h : p∈S) := (pp p h).factorization_pos_of_dvd hn.ne_zero (Nat.dvd_of_mem_primeFactors h)
  have yp (p : ℕ) (h : p∈S) : 2≤Y p := OMA.R_OeisA224_conjecture_R1.two_le_a _
    ((pp p h).two_le.trans (Nat.le_pow (ep p h)))
  have px : (∏ p∈S,X p)=n := (Nat.prod_primeFactors_pow_factorization hn.ne_zero).symm
  have py : (∏ p∈S,Y p)=a n := (factors_count n hn.ne_zero).symm
  have low := Finset.prod_le_prod' (s:=S) (fun p h => (atom (pp p h) (po p h) (ep p h)).1)
  have high := Finset.prod_le_prod' (s:=S) (fun p h => (atom (pp p h) (po p h) (ep p h)).2)
  change (∏ p∈S,(2*Y p*(if n.factorization p=1 then p else 1))) ≤
    ∏ p∈S,(X p*(if n.factorization p=1 then p+1 else 1)) at low
  change (∏ p∈S,(X p*(if n.factorization p≠1 then p else 1))) ≤
    ∏ p∈S,((2*Y p-1)*(if n.factorization p≠1 then p+1 else 1)) at high
  simp only [Finset.prod_mul_distrib,Finset.prod_const,py,px,←Finset.prod_filter] at low high
  have ipos : 0 < ∏ p∈I,p := Finset.prod_pos (fun p h => (pp p (Finset.mem_filter.mp h).1).pos)
  have rpos : 0 < ∏ p∈R,p := Finset.prod_pos (fun p h => (pp p (Finset.mem_filter.mp h).1).pos)
  have lo := transfer ipos low (packing I U (fun p h =>
    ⟨po p (Finset.mem_filter.mp h).1,small p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2⟩))
  have hi := transfer rpos high (packing R V (fun p h =>
    ⟨po p (Finset.mem_filter.mp h).1,repeated p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2⟩))
  let ys := S.toList.map Y
  have margin := product_margin ys (by
    intro d hd; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact yp p (Finset.mem_toList.mp hp)) (by simpa [ys,S] using rank)
  have eq : (ys.map (fun d => 2*d-1)).prod=(∏ p∈S,(2*Y p-1)) := by
    simpa [ys,List.map_map,Function.comp_def] using (Finset.prod_map_toList S (fun p => 2*Y p-1))
  have yprod : ys.prod=a n := (Finset.prod_map_toList S Y).trans py
  have len : ys.length=S.card := by simp [ys]
  rw [eq,yprod,len] at margin
  have hhi := hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left margin 2))
  have ap := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  have kp : 0<k := by
    by_contra! h; simp [show k=0 by omega] at E
    have := Nat.one_lt_pow (by decide : 2≠0) hn; omega
  have strict : n^2<k*(a n)^2 := by
    nlinarith only [E,congrArg (fun z : ℕ => k*a n*z) (Nat.sub_add_cancel (show 1≤a n by omega)),
      Nat.mul_le_mul kp ap]
  have less : k*(a n-1)^2<n^2 := by
    nlinarith only [E,congrArg (fun z : ℕ => k*(a n-1)*z) (Nat.sub_add_cancel (show 1≤a n by omega)),
      Nat.zero_le (k*(a n-1))]
  have two : (2^S.card)^2=4^S.card := by rw [←pow_mul,mul_comm,pow_mul]; rfl
  change U*4^S.card < (U+2*I.card)*k ∧ V*k < (V+2*R.card)*4^S.card
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=(a n)^2)
    have t := lo.trans_lt (Nat.mul_lt_mul_of_pos_left strict (show 0<U+2*I.card by omega))
    simpa only [mul_pow,two,mul_assoc,mul_comm,mul_left_comm] using t
  · apply Nat.lt_of_mul_lt_mul_right (a:=(a n-1)^2)
    have t := (Nat.mul_lt_mul_of_pos_left less v).trans_le hhi
    simpa only [mul_pow,two,mul_assoc,mul_comm,mul_left_comm] using t

end OrdowskiSupport

/- An effective height depending on the quotient alone, uniformly in the prime support. -/
namespace OrdowskiSupport
open Finset OeisA224

private theorem comparison {r : ℕ} (rank : 2≤r) : (r+1)*3^r≤2*4^r := by
  induction r,rank using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ,pow_succ]
    have step := Nat.mul_le_mul_right (3^r) (show 3*(r+1+1)≤4*(r+1) by omega)
    nlinarith only [step,ih]

theorem quotient_height {n k : ℕ} (odd : Odd n) (hr : 3≤n.primeFactors.card)
    (eqn : n^2=a n*(a n-1)*k+1) :
    let h := ∑ p∈n.primeFactors, if n.factorization p=1 then 1 else 2
    2^h < k ∧ n ≤ (512*k^3)^((3^(Nat.log 2 (k-1))-1)/2) := by
  let S := n.primeFactors
  let r := S.card
  let I := S.filter (fun p => n.factorization p=1)
  let s := I.card
  let h := ∑ p∈S, if n.factorization p=1 then 1 else 2
  have bound (p : ℕ) (hp : p∈S) : 2+1≤p := by
    obtain ⟨i,hi⟩ := Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp)
    have pr := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have low := (quotient_bands odd (by omega) (by decide : 0<2) (by decide : 0<2)
    (fun p hp _ => bound p hp) (fun p hp _ => bound p hp) eqn).1
  change 2*4^r<(2+2*s)*k at low
  have gap : 4^r<(1+s)*k := by nlinarith only [low]
  have shape : h+s=2*r := by
    have count : s=∑ p∈S,if n.factorization p=1 then 1 else 0 := by simp [s,I]
    dsimp only [h,r]
    rw [count,←Finset.sum_add_distrib]
    calc
      _ = ∑ _p∈S,2 := by
        apply Finset.sum_congr rfl
        intro p _
        split <;> simp_all only [if_pos,if_neg] <;> omega
      _ = _ := by simp [mul_comm]
  have expo : 2^h*2^s=4^r := by rw [←pow_add,shape,pow_mul]; rfl
  have aux := Nat.lt_two_pow_self (n:=s)
  have depth : 2^h<k := by
    by_contra! bad
    nlinarith only [Nat.mul_le_mul (show 1+s≤2^s by omega) bad,gap,expo]
  have sc : s≤r := Finset.card_filter_le ..
  have rank2 : 2≤r := by exact le_trans (by decide : 2≤3) hr
  have smallBase : 3^r≤2*k := by
    apply Nat.le_of_mul_le_mul_right (c:=r+1) _ (by omega)
    have c := comparison rank2
    nlinarith only [c,gap,Nat.mul_le_mul_right k sc]
  have cubic : 27^r=(3^r)^3 := by rw [←pow_mul,mul_comm,pow_mul]; rfl
  have coef : 64*27^r≤512*k^3 := by
    rw [cubic]
    nlinarith only [Nat.pow_le_pow_left smallBase 3]
  have kp : 0<k := (pow_pos (by decide : 0<2) _).trans depth
  have pos : 0<512*k^3 := by positivity
  have hg : h≤Nat.log 2 (k-1) := Nat.le_log_of_pow_le (by decide) (by omega : 2^h≤k-1)
  have upper : (3^h-1)/2≤(3^(Nat.log 2 (k-1))-1)/2 := by
    have := Nat.pow_le_pow_right (by decide : 0<3) hg
    omega
  have cong : n^2 ≡ 1 [MOD a n*(a n-1)] := by
    rw [eqn,show a n*(a n-1)*k+1=1+a n*(a n-1)*k by ring]
    exact Nat.add_mul_mod_self_left ..
  have ht := OrdowskiProductBand.height_product odd hr rfl cong
  change n≤(64*27^r)^((3^h-1)/2) at ht
  exact ⟨depth,ht.trans ((Nat.pow_le_pow_left coef _).trans (Nat.pow_le_pow_right pos upper))⟩

end OrdowskiSupport

/- Primitive coordinates for the quotient equation and the fixed-quotient search. -/
open OeisA224
namespace OrdowskiPellHeight

/-- Removing the content from the two odd coordinates divides the norm by its square. -/
theorem normalize {n A k : ℕ} (odd : Odd n) (ha : 2 ≤ A) (hk : 4 < k)
    (sol : n^2=A*(A-1)*k+1) :
    ∃ d x y : ℕ, Odd d ∧ Odd x ∧ Odd y ∧ x.Coprime y ∧ y<x ∧ n=d*x ∧
      2*A=d*y+1 ∧ d^2 ∣ k-4 ∧ 4*x^2+(k-4)/d^2=k*y^2 := by
  let b := 2*A-1
  let d := n.gcd b
  let x := n/d
  let y := b/d
  have bp : b+1=2*A := by dsimp [b]; omega
  have bo : Odd b := ⟨A-1,by omega⟩
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ odd.pos
  have nx : n=d*x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n b)).symm
  have byy : b=d*y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n b)).symm
  have od := Odd.of_dvd_nat odd (Nat.gcd_dvd_left n b)
  have ox : Odd x := Odd.of_dvd_nat odd ⟨d,by rw [mul_comm]; exact nx⟩
  have oy : Odd y := Odd.of_dvd_nat bo ⟨d,by rw [mul_comm]; exact byy⟩
  have pred : A-1+1=A := by omega
  have counts : b^2=4*(A*(A-1))+1 := by
    calc b^2 = (2*(A-1)+1)^2 := by rw [show b=2*(A-1)+1 by omega]
         _ = 4*((A-1+1)*(A-1))+1 := by ring
         _ = _ := by rw [pred]
  have ksub : k-4+4=k := by omega
  have bs : b^2<n^2 := by
    have gap := Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos (by omega : 0<A) (by omega : 0<A-1))
    nlinarith only [sol,counts,gap]
  have yx : y<x := by
    by_contra! ge
    have le : n≤b := nx ▸ byy ▸ Nat.mul_le_mul_left d ge
    exact bs.not_ge (Nat.pow_le_pow_left le 2)
  have ident : d^2*(4*x^2)+(k-4)=d^2*(k*y^2) := by
    calc d^2*(4*x^2)+(k-4) = 4*n^2+(k-4) := by rw [nx]; ring
         _ = k*b^2 := by rw [sol,counts]; nlinarith only [ksub]
         _ = _ := by rw [byy]; ring
  have divides : d^2 ∣ k-4 := by
    have h : d^2 ∣ d^2*(4*x^2)+(k-4) := ident ▸ dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
  have norm : 4*x^2+(k-4)/d^2=k*y^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos dp 2)
    rwa [Nat.mul_add,Nat.mul_div_cancel' divides]
  exact ⟨d,x,y,od,ox,oy,Nat.coprime_div_gcd_div_gcd dp,yx,nx,by omega,divides,norm⟩

end OrdowskiPellHeight

/- Generate positive points of a negative Pell norm from finitely many small seeds. -/
namespace OrdowskiPellOrbit

theorem covers {k c u v z y : ℤ} (kc : 0<c) (ck : c<k) (u1 : 1<u) (vp : 0<v)
    (unit : u^2-k*v^2=1) (zp : 0≤z) (yp : 0<y) (norm : k*y^2-z^2=c) :
    ∃ a b : ℤ, ∃ m : ℕ, 0≤a ∧ 0<b ∧ b<u ∧ k*b^2-a^2=c ∧
      ((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m] (a,b)=(z,y) ∧ u^m*b≤y := by
  by_cases base : y<u
  · exact ⟨z,y,0,zp,yp,base,norm,rfl,by simp⟩
  have kp : 0<k := by omega
  have up : 0<u := by omega
  have uy : u≤y := by omega
  let Z := u*z-k*v*y
  let Y := u*y-v*z
  have large : u^2*c<k*y^2 := calc
    _ < u^2*k := mul_lt_mul_of_pos_left ck (sq_pos_of_pos up)
    _ ≤ _ := by simpa only [mul_comm k] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ up.le uy 2) kp.le
  have comp : (u*z)^2-(k*v*y)^2=k*y^2-u^2*c := by
    linear_combination k*y^2*unit-u^2*norm
  have znew : 0<Z := by
    by_contra! bad
    have le : u*z≤k*v*y := by dsimp [Z] at bad; omega
    have bound := pow_le_pow_left₀ (mul_nonneg up.le zp) le 2
    omega
  have posComp : (u*y)^2-(v*z)^2=y^2+v^2*c := by
    linear_combination y^2*unit+v^2*norm
  have ynew : 0<Y := by
    by_contra! bad
    have le : u*y≤v*z := by dsimp [Y] at bad; omega
    have bound := pow_le_pow_left₀ (mul_nonneg up.le yp.le) le 2
    nlinarith only [bound,posComp,sq_pos_of_pos yp,mul_nonneg (sq_nonneg v) kc.le]
  have backZ : u*Z+k*v*Y=z := by dsimp [Z,Y]; linear_combination z*unit
  have backY : v*Z+u*Y=y := by dsimp [Z,Y]; linear_combination y*unit
  have smaller : Y<y := by
    nlinarith only [backY,mul_pos vp znew, mul_nonneg (show 0≤u-1 by omega) ynew.le]
  have newNorm : k*Y^2-Z^2=c := by
    dsimp [Z,Y]
    linear_combination (k*y^2-z^2)*unit+norm
  obtain ⟨a,b,m,ap,bp,small,seed,orbit,growth⟩ := covers kc ck u1 vp unit znew.le ynew newNorm
  refine ⟨a,b,m+1,ap,bp,small,seed,?_,?_⟩
  · rw [Function.iterate_succ_apply',orbit]
    exact Prod.ext backZ backY
  · rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left growth up.le).trans (by linarith only [backY,mul_nonneg vp.le znew.le])
termination_by y.toNat
decreasing_by omega

theorem unit_exists {k : ℕ} (kp : 0<k) (nsq : ¬IsSquare k) :
    ∃ u v : ℤ, 1<u ∧ 0<v ∧ u^2-(k:ℤ)*v^2=1 := by
  obtain ⟨s,up,vp⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0:ℤ)<k by exact_mod_cast kp) (fun h => nsq (Int.isSquare_natCast_iff.mp h))
  exact ⟨s.x,s.y,up,vp,s.prop⟩

end OrdowskiPellOrbit

/- A disjoint finite list of starting points and a logarithmic number of advances per orbit. -/
namespace OrdowskiPellOrbit

private theorem advance_injective {k u v : ℤ} (unit : u^2-k*v^2=1) :
    Function.Injective ((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2))) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ eq
  have e₁ : u*a+k*v*b=u*x+k*v*y := congrArg Prod.fst eq
  have e₂ : v*a+u*b=v*x+u*y := congrArg Prod.snd eq
  apply Prod.ext
  · change a=x
    linear_combination u*e₁-k*v*e₂-(a-x)*unit
  · change b=y
    linear_combination u*e₂-v*e₁-(b-y)*unit

private theorem remains_positive {k u v : ℤ} (kp : 0<k) (up : 0<u) (vp : 0<v)
    {a b : ℤ} (ap : 0≤a) (bp : 0<b) (m : ℕ) :
    0≤(((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m] (a,b)).1 ∧ 0<(((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m] (a,b)).2 := by
  induction m with
  | zero => exact ⟨ap,bp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change 0≤u*_+k*v*_ ∧ 0<v*_+u*_
    exact ⟨add_nonneg (mul_nonneg up.le ih.1) (mul_nonneg (mul_pos kp vp).le ih.2.le),
      add_pos_of_nonneg_of_pos (mul_nonneg vp.le ih.1) (mul_pos up ih.2)⟩

private theorem outside_seed {k u v : ℤ} (kp : 0<k) (up : 0<u) (vp : 0<v)
    {a b : ℤ} (ap : 0≤a) (bp : 0<b) (m : ℕ) :
    u≤(((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m+1] (a,b)).2 := by
  have h := remains_positive kp up vp ap bp m
  rw [Function.iterate_succ_apply']
  change u≤v*_+u*_
  have one := mul_le_mul_of_nonneg_left (show 1≤(((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m] (a,b)).2 by omega) up.le
  linarith only [one,mul_nonneg vp.le h.1]

theorem unique_seed {k u v : ℤ} (kp : 0<k) (up : 1<u) (vp : 0<v) (unit : u^2-k*v^2=1)
    {a b A B : ℤ} (ap : 0≤a) (bp : 0<b) (small : b<u)
    (Ap : 0≤A) (Bp : 0<B) (Small : B<u) (m n : ℕ)
    (eq : ((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m] (a,b)=((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[n] (A,B)) :
    m=n ∧ a=A ∧ b=B := by
  have pos : 0<u := by omega
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    | succ n =>
      have le := outside_seed kp pos vp Ap Bp n
      rw [←eq] at le
      exact False.elim (small.not_ge le)
  | succ m ih =>
    cases n with
    | zero =>
      have le := outside_seed kp pos vp ap bp m
      rw [eq] at le
      exact False.elim (Small.not_ge le)
    | succ n =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at eq
      obtain ⟨mn,e,f⟩ := ih n (advance_injective unit eq)
      exact ⟨congrArg Nat.succ mn,e,f⟩

/-- The unit is shared by every content and every point for the given quotient. -/
theorem enumerate_quotient {k : ℕ} (big : 4<k) (nsq : ¬IsSquare k) :
    ∃ u v : ℤ, 1<u ∧ 0<v ∧ u^2-(k:ℤ)*v^2=1 ∧
    ∀ d x y : ℕ, 0<d → d^2 ∣ k-4 → 0<y → y<x → 4*x^2+(k-4)/d^2=k*y^2 →
      ∃ a b : ℤ, ∃ m : ℕ, 0≤a ∧ 0<b ∧ b<u ∧ a^2<(k:ℤ)*u^2 ∧
        (k:ℤ)*b^2-a^2=(((k-4)/d^2:ℕ):ℤ) ∧
        ((fun w : ℤ × ℤ => (u*w.1+k*v*w.2,v*w.1+u*w.2)))^[m] (a,b)=(2*(x:ℤ),(y:ℤ)) ∧ u^m*b<(x:ℤ) := by
  obtain ⟨u,v,up,vp,unit⟩ := unit_exists (by omega : 0<k) nsq
  refine ⟨u,v,up,vp,unit,?_⟩
  intro d x y dp dv yp lt norm
  let c := (k-4)/d^2
  have cp : 0<c := Nat.div_pos (Nat.le_of_dvd (by omega) dv) (pow_pos dp 2)
  have ck : c<k := (Nat.div_le_self ..).trans_lt (by omega : k-4<k)
  have Cp : (0:ℤ)<c := by exact_mod_cast cp
  have Ck : (c:ℤ)<k := by exact_mod_cast ck
  have Yp : (0:ℤ)<y := by exact_mod_cast yp
  have Yx : (y:ℤ)<x := by exact_mod_cast lt
  have eq : (k:ℤ)*(y:ℤ)^2-(2*(x:ℤ))^2=c := by
    have tmp : (4:ℤ)*(x:ℤ)^2+c=(k:ℤ)*(y:ℤ)^2 := by exact_mod_cast norm
    nlinarith only [tmp]
  obtain ⟨a,b,m,ap,bp,small,seed,orbit,growth⟩ :=
    covers Cp Ck up vp unit (by positivity : 0≤2*(x:ℤ)) Yp eq
  have bs : b^2≤u^2 := pow_le_pow_left₀ bp.le small.le 2
  exact ⟨a,b,m,ap,bp,small,by linarith only [mul_le_mul_of_nonneg_left bs (Cp.trans Ck).le,seed,Cp],
    seed,orbit,growth.trans_lt Yx⟩

end OrdowskiPellOrbit

/- Two primitive Pell tests at each nonsquare quotient. -/
namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R5
open OeisA224

/-- A primitive point on 4x²+(k-4)=ky² cannot have the required square count. -/
def H1 : Prop :=
  ∀ k x y : ℕ, 4<k → ¬IsSquare k → Odd x → Odd y → x.Coprime y → y<x →
    3≤x.primeFactors.card → x≤(512*k^3)^((3^(Nat.log 2 (k-1))-1)/2) →
    4*x^2+(k-4)=k*y^2 → 2*a x≠y+1

/-- Nontrivial content must be an odd square divisor of the shifted quotient. -/
def H2 : Prop :=
  ∀ k d x y : ℕ, 4<k → ¬IsSquare k → 1<d → Odd d → d^2 ∣ k-4 →
    Odd x → Odd y → x.Coprime y → y<x → 3≤(d*x).primeFactors.card →
    x≤(512*k^3)^((3^(Nat.log 2 (k-1))-1)/2)/d →
    4*x^2+(k-4)/d^2=k*y^2 → 2*a (d*x)≠d*y+1

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R1_H2_R1.H2 := by
  intro primitive scaled n odd rank cong
  have hn : 1<n := by by_contra! low; interval_cases n <;> simp at rank
  obtain ⟨k,big,_,_,nsq,eqn⟩ := OrdowskiProductBand.counterexample_quotient n odd rank cong
  obtain ⟨_,bound⟩ := OrdowskiSupport.quotient_height odd rank eqn
  have ha := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  obtain ⟨d,x,y,od,ox,oy,cop,lt,nx,count,dvd,norm⟩ :=
    OrdowskiPellHeight.normalize odd ha big eqn
  subst n
  by_cases one : d=1
  · subst d
    simp only [one_mul,one_pow,Nat.div_one] at *
    exact primitive k x y big nsq ox oy cop lt rank bound norm count
  · have dp := od.pos
    have lim : x≤(512*k^3)^((3^(Nat.log 2 (k-1))-1)/2)/d :=
      (Nat.le_div_iff_mul_le dp).mpr (by simpa only [mul_comm x d] using bound)
    exact scaled k d x y big nsq (by omega) od dvd ox oy cop lt rank lim norm count

end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R5
