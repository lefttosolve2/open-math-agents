import OMAReductions.R_OeisA224_conjecture_R2
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
Ordowski's square-residue congruence: OeisA224.conjecture.R2.H2.
Credit: @ECqwq, with Codex.
CRT and local counting arguments: @HudZah. Prime counts: @BetAdmin237 and the R2 parent.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.lean

A prime-power factor of a(a−1) forces a³≤9n² via two nearby multiples of n±1.
The factorization of the square count then confines every local modulus to 486.
The coverage argument and the finite arithmetic certificate are both checked in Lean.
-/

-- CRT and the local square-count formulas are taken from the merged reductions by @HudZah.

open Finset OeisA224
namespace OrdowskiCounts

theorem count_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    a (m*n) = a m * a n := by
  let sqs (R : Type) [Monoid R] [Fintype R] [DecidableEq R] : Finset R :=
    Finset.univ.image fun t : R => t^2

  have mem_sqs {R : Type} [Monoid R] [Fintype R] [DecidableEq R] (x : R) :
      x ∈ sqs R ↔ ∃ r : R, r^2 = x := by simp [sqs]

  have count_mod (n : ℕ) [NeZero n] : a n = (sqs (ZMod n)).card := by
    have eq : (Finset.range n).image (fun k : ℕ => k^2 % n) =
        (sqs (ZMod n)).image ZMod.val := by
      ext x
      constructor
      · rintro hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(k : ZMod n)^2, (mem_sqs _).mpr ⟨k, rfl⟩,
          by rw [← Nat.cast_pow, ZMod.val_natCast]⟩
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, rfl⟩ := (mem_sqs _).mp hv
        exact Finset.mem_image.mpr ⟨w.val, Finset.mem_range.mpr (ZMod.val_lt _),
          by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
    rw [a, if_neg (NeZero.ne n), eq, Finset.card_image_of_injective _ (ZMod.val_injective _)]

  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let e := ZMod.chineseRemainder h
  have eq : (sqs (ZMod (m*n))).image e = sqs (ZMod m) ×ˢ sqs (ZMod n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, rfl⟩ := (mem_sqs _).mp hy
      rw [map_pow]
      exact Finset.mem_product.mpr ⟨(mem_sqs _).mpr ⟨(e w).1, rfl⟩, (mem_sqs _).mpr ⟨(e w).2, rfl⟩⟩
    · intro hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      obtain ⟨b, hb⟩ := (mem_sqs _).mp h1
      obtain ⟨c, hc⟩ := (mem_sqs _).mp h2
      let w := e.symm (b,c)
      refine Finset.mem_image.mpr ⟨w^2, (mem_sqs _).mpr ⟨w, rfl⟩, ?_⟩
      rw [map_pow, show e w = (b,c) from e.apply_symm_apply _]
      exact Prod.ext hb hc
  rw [count_mod, count_mod m, count_mod n, ← Finset.card_product, ← eq,
    Finset.card_image_of_injective _ e.injective]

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
  rw [OMA.R_OeisA224_conjecture_R2.card_squares_prime p hp hodd]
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

theorem prod_counts (n : ℕ) (hz : n ≠ 0) :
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
  exact count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

end OrdowskiCounts

namespace OrdowskiGap

/-- A prime power dividing (n-1)(n+1) for odd n divides 2(n-1) or 2(n+1). -/
theorem sign_dvd {b n : ℕ} (pp : IsPrimePow b) (odd : Odd n) (test : b ∣ n^2-1) :
    b ∣ 2*(n-1) ∨ b ∣ 2*(n+1) := by
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp pp
  obtain ⟨t,rfl⟩ := odd
  have prod : (2*t+1)^2-1 = (4*t)*(t+1) := by
    have := show (2*t+1)^2 = (4*t)*(t+1)+1 by ring
    omega
  rw [prod] at test
  by_cases h : p ∣ t+1
  · have nt : ¬p ∣ t := fun d => hp.not_dvd_one (by simpa using Nat.dvd_sub h d)
    have test' : p^e ∣ (4*(t+1))*t := by rwa [show 4*(t+1)*t=4*t*(t+1) by ring]
    right
    rw [show 2*(2*t+1+1) = 4*(t+1) by omega]
    exact (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right e nt test'
  · left
    simpa [show 2*(2*t)=4*t by ring] using
      (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right e h test

/-- The coprime consecutive factors b,c turn a prime-power condition into a
cubic size bound. This lemma contains no square-residue count assumptions. -/
private theorem size_aux {a b c n k h s d : ℤ} (which : a=b ∨ a=c)
    (bp : 0<b) (cp : 0<c) (np : 2≤n)
    (kp : 4<k) (diff : b=c+d) (ds : d=1 ∨ d= -1) (ss : s=1 ∨ s= -1)
    (eq : n^2=b*c*k+1) (mult : b*h=2*(n+s)) : a^3 ≤ 9*n^2 := by
  have s2 : s^2=1 := by rcases ss with rfl|rfl <;> norm_num
  have d2 : d^2=1 := by rcases ds with rfl|rfl <;> norm_num
  have hp : 0<h := by
    by_contra! hh
    have hbh := mul_nonpos_of_nonneg_of_nonpos bp.le hh
    rcases ss with h|h <;> omega
  have big : b+c<n := by
    have sq : (b+c)^2 = 4*b*c+1 := by rw [diff]; nlinarith only [d2]
    have larger : (b+c)^2<n^2 := by nlinarith only [sq,eq,mul_pos (mul_pos bp cp) (sub_pos.mpr kp)]
    nlinarith only [larger,bp,cp,np]
  have bn : 2*b≤n := by rcases ds with h|h <;> omega
  have fact : b*(h*(b*h-4*s))=b*(4*c*k) := by
    calc
      _ = (b*h)*(b*h-4*s) := by ring
      _ = 4*(n^2-s^2) := by rw [mult]; ring
      _ = _ := by rw [eq,s2]; ring
  have lin := mul_left_cancel₀ bp.ne' fact
  have z : c*(4*k-h^2)=h*(d*h-4*s) := by rw [diff] at lin; linarith only [show c*(4*k-h^2)-h*(d*h-4*s)=4*c*k-h*((c+d)*h-4*s) by ring,lin]
  have nz : 4*k-h^2≠0 := by
    intro zero
    rw [zero,mul_zero] at z
    have zero' := (mul_eq_zero.mp z.symm).resolve_left hp.ne'
    have hsq : (d*h)^2=(4*s)^2 := congrArg (fun x : ℤ => x^2) (sub_eq_zero.mp zero')
    rw [mul_pow,mul_pow,d2,s2] at hsq
    nlinarith only [hsq,zero,kp]
  have bound : c ≤ h*(h+4) := by
    have low : c ≤ |c*(4*k-h^2)| := by
      rw [abs_mul,abs_of_pos cp]
      nlinarith only [mul_nonneg cp.le (show 0≤|4*k-h^2|-1 by have := abs_pos.mpr nz; omega)]
    rw [z,abs_mul,abs_of_pos hp] at low
    have ab : |d*h-4*s|≤h+4 := by
      rw [abs_le]; rcases ds with a|a <;> rcases ss with b|b <;> subst d <;> subst s <;> constructor <;> linarith
    exact low.trans (mul_le_mul_of_nonneg_left ab hp.le)
  have an : 2*a ≤ n := by rcases which with w|w <;> rcases ds with v|v <;> omega
  have ap : 0<a := by rcases which with w|w <;> omega
  by_cases small : a ≤ 36
  · have aa := mul_le_mul small (le_refl (a^2)) (sq_nonneg a) (by decide : (0:ℤ)≤36)
    have nn := mul_self_le_mul_self (show 0≤2*a by omega) an
    nlinarith only [aa,nn]
  have ba : 36*a ≤ 37*b := by rcases which with w|w <;> rcases ds with v|v <;> omega
  have ca : 36*a ≤ 37*c := by rcases which with w|w <;> rcases ds with v|v <;> omega
  have scale := mul_le_mul ca (mul_self_le_mul_self (show 0≤36*a by omega) ba)
    (mul_self_nonneg _) (show 0≤37*c by omega)
  have hb : 36*(h*b) ≤ 73*n := by rcases ss with v|v <;> rw [mul_comm h b,mult,v] <;> omega
  have hb' : 36*(h*b+4*b) ≤ 145*n := by omega
  have upper := mul_le_mul hb hb' (by positivity) (by positivity)
  have middle := mul_le_mul_of_nonneg_right bound (sq_nonneg b)
  nlinarith only [scale,upper,middle,sq_nonneg n]

theorem small_ratio {n a k : ℕ} (odd : Odd n) (np : 2≤n) (ap : 2≤a) (kp : 4<k)
    (test : n^2=a*(a-1)*k+1) (pow : IsPrimePow a ∨ IsPrimePow (a-1)) :
    a^3 ≤ 9*n^2 := by
  have split {b c : ℕ} (pp : IsPrimePow b) (bc : b*c=a*(a-1))
      (diff : (b:ℤ)=(c:ℤ)+1 ∨ (b:ℤ)=(c:ℤ)-1) (bp : 0<b) (cp : 0<c)
      (which : (a:ℤ)=b ∨ (a:ℤ)=c) : (a:ℤ)^3 ≤ 9*(n:ℤ)^2 := by
    have equation : n^2=b*c*k+1 := by rwa [bc]
    have dvd : b ∣ n^2-1 := ⟨c*k,by rw [equation]; simp [Nat.mul_assoc]⟩
    have eqz : (n:ℤ)^2=(b:ℤ)*c*k+1 := by exact_mod_cast equation
    have bpos : 0<(b:ℤ) := by exact_mod_cast bp
    have cpos : 0<(c:ℤ) := by exact_mod_cast cp
    have big : 2≤(n:ℤ) := by exact_mod_cast np
    have kg : 4<(k:ℤ) := by exact_mod_cast kp
    obtain ⟨d,hd,ds⟩ : ∃ d : ℤ, (b:ℤ)=c+d ∧ (d=1 ∨ d= -1) := by
      rcases diff with h|h
      · exact ⟨1,h,Or.inl rfl⟩
      · exact ⟨-1,by omega,Or.inr rfl⟩
    rcases sign_dvd pp odd dvd with ⟨h,eq⟩|⟨h,eq⟩
    · apply size_aux (h := (h:ℤ)) (s := -1) which bpos cpos big kg hd ds (Or.inr rfl) eqz
      have ez : 2*((n:ℤ)-1)=(b:ℤ)*h := by
        have eq' : 2*((n-1:ℕ):ℤ)=(b:ℤ)*h := by exact_mod_cast eq
        omega
      omega
    · apply size_aux (h := (h:ℤ)) (s := 1) which bpos cpos big kg hd ds (Or.inl rfl) eqz
      exact_mod_cast eq.symm
  have pred : ((a-1:ℕ):ℤ)=(a:ℤ)-1 := Int.ofNat_sub (by omega)
  rcases pow with h|h
  · exact_mod_cast split (c := a-1) h rfl (Or.inl (by omega)) (by omega) (by omega) (Or.inl rfl)
  · exact_mod_cast split (c := a) h (Nat.mul_comm ..) (Or.inr pred) (by omega) (by omega) (Or.inr rfl)

end OrdowskiGap

namespace OrdowskiFinite

/-- Square count at an odd prime power, in a form usable for evaluation. -/
def countAt (p e : ℕ) : ℕ :=
  (p*p^e + (if e%2=0 then p+2 else 2*p+1)) / (2*(p+1))

private theorem small_local_table :
    ∀ p : Fin 27, ∀ e : Fin 3, p.val.Prime → 3≤p.val → 0<e.val →
      (p.val^e.val)^2 ≤ (if p.val=3 then 2 else 1)*(countAt p.val e.val)^3 := by decide

theorem local_bounds {p e r : ℕ} (hp : p.Prime) (po : 3≤p) (he : 0<e)
    (eqn : 2*(p+1)*r=p*p^e+(if e%2=0 then p+2 else 2*p+1)) :
    0<r ∧ p^e ≤ 3*r ∧ (p^e)^2 ≤ (if p=3 then 2 else 1)*r^3 ∧ r=countAt p e := by
  let u := p^e
  have up : 0<u := pow_pos hp.pos _
  have linear : u ≤ 3*r := by
    apply Nat.le_of_mul_le_mul_left (c := p) _ hp.pos
    have le : p*u ≤ 2*(p+1)*r := by dsimp [u]; omega
    nlinarith only [le,Nat.mul_le_mul_right r (show 2*(p+1) ≤ 3*p by omega)]
  have form : r=countAt p e := by
    unfold countAt
    rw [←eqn, Nat.mul_div_cancel_left _ (by positivity : 0<2*(p+1))]
  refine ⟨by omega,linear,?_,form⟩
  by_cases big : 27 ≤ u
  · have cube := Nat.pow_le_pow_left linear 3
    have lower := Nat.mul_le_mul_right (u^2) big
    have solid : u^2 ≤ r^3 := by nlinarith only [cube,lower]
    change u^2 ≤ _
    split <;> omega
  · have pl : p<27 := lt_of_le_of_lt (Nat.le_pow he) (by omega : u<27)
    have el : e<3 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left po 3
      have h2 := Nat.pow_le_pow_right hp.pos h
      dsimp [u] at big
      norm_num at h1
      omega
    rw [form]
    exact small_local_table ⟨p,pl⟩ ⟨e,el⟩ hp po he

theorem prod_bound (s : Finset ℕ) (U R : ℕ → ℕ)
    (hr : ∀ p ∈ s, (U p)^2 ≤ (if p=3 then 2 else 1)*(R p)^3) :
    (∏ p ∈ s, U p)^2 ≤ 2*(∏ p ∈ s, R p)^3 := by
  classical
  have h := Finset.prod_le_prod' hr
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_pow] at h
  have coeff : (∏ p ∈ s, (if p=3 then 2 else 1 : ℕ)) ≤ 2 := by
    simp [Finset.prod_ite_eq']
    split <;> decide
  exact h.trans (Nat.mul_le_mul_right _ coeff)

theorem prefix_bound {m b v w : ℕ} (wp : 0<w) (tail : v^2 ≤ 2*w^3)
    (size : (b*w)^3 ≤ 9*(m*v)^2) : b^3 ≤ 18*m^2 := by
  apply Nat.le_of_mul_le_mul_right (c := w^3) _ (pow_pos wp _)
  rw [mul_pow,mul_pow] at size
  nlinarith only [size,Nat.mul_le_mul_left (9*m^2) tail]

theorem atom_bound {u r : ℕ} (up : 0<u) (linear : u≤3*r) (size : r^3≤18*u^2) :
    u≤486 := by
  apply Nat.le_of_mul_le_mul_right (c := u^2) _ (pow_pos up _)
  nlinarith only [Nat.pow_le_pow_left linear 3,size]

end OrdowskiFinite

namespace OrdowskiFinite

abbrev Group := ℕ × List (ℕ × ℕ)

def choices (p : ℕ) : List (ℕ × ℕ) :=
  (((List.range 6).filter (fun e => 0<e && p^e≤486)).map (fun e => (p^e,countAt p e)))

def sieve (p : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19].all (fun d => decide (d=p ∨ p%d≠0))

theorem sieve_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_cases eq : d=p
  · exact Or.inl eq
  right
  intro zero
  have fac := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero zero)
  simp at hd
  omega

def groups : List Group :=
  (((List.range 487).filter (fun p => sieve p && 3≤p)).map (fun p => (p,choices p)))

theorem groups_ordered : groups.Pairwise (fun g h => g.1≤h.1) := by
  apply List.pairwise_map.mpr
  exact ((List.pairwise_lt_range (n := 487)).imp (fun h => Nat.le_of_lt h)).sublist
    (List.filter_sublist)

theorem covered {p e : ℕ} (hp : p.Prime) (po : 3≤p) (he : 0<e) (cap : p^e ≤ 486) :
    ∃ g ∈ groups, g.1=p ∧ (p^e,countAt p e) ∈ g.2 := by
  have pc : p<487 := by have := Nat.le_pow (a := p) he; omega
  have ec : e<6 := by
    by_contra! bad
    have h := (Nat.pow_le_pow_left po 6).trans (Nat.pow_le_pow_right hp.pos bad)
    norm_num at h
    omega
  refine ⟨(p,choices p),?_,rfl,?_⟩
  · apply List.mem_map.mpr
    exact ⟨p,by simp [List.mem_filter, pc, sieve_prime hp, po],rfl⟩
  · apply List.mem_map.mpr
    exact ⟨e,by simp [List.mem_filter, ec, he, cap],rfl⟩

def passes (m b : ℕ) : Bool :=
  decide ((m^2-1) % (b*(b-1)) ≠ 0 ∨ m^2 ≤ 4*(b*(b-1))+1)

def check (gs : List Group) : ℕ → ℕ → Bool :=
  gs.foldr (fun g rest m b =>
    if 486*m^2 < g.1*b^3 then passes m b
    else rest m b && g.2.all (fun x =>
      decide (18*(m*x.1)^2 < (b*x.2)^3) || rest (m*x.1) (b*x.2))) passes

theorem check_cons (g : Group) (gs : List Group) (m b : ℕ) :
    check (g::gs) m b = (if 486*m^2 < g.1*b^3 then passes m b
      else check gs m b && g.2.all (fun x =>
        decide (18*(m*x.1)^2 < (b*x.2)^3) || check gs (m*x.1) (b*x.2))) := rfl

theorem next_bound {u r m b : ℕ} (up : 0<u) (lin : u≤3*r)
    (part : (b*r)^3 ≤ 18*(m*u)^2) : u*b^3 ≤ 486*m^2 := by
  apply Nat.le_of_mul_le_mul_right (c := u^2) _ (pow_pos up _)
  have scale := Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left lin 3)
  rw [mul_pow,mul_pow] at part
  nlinarith only [part,scale]

theorem check_sound (U R : ℕ → ℕ) {n a : ℕ} (size : a^3 ≤ 9*n^2)
    (gs : List Group) (ordered : gs.Pairwise (fun g h => g.1≤h.1))
    (s : Finset ℕ) (m b : ℕ)
    (cover : ∀ p ∈ s, ∃ g ∈ gs, g.1=p ∧ (U p,R p)∈g.2)
    (pos : ∀ p ∈ s, 0<R p)
    (linear : ∀ p ∈ s, 0<U p ∧ p≤U p ∧ U p≤3*R p)
    (localBound : ∀ p ∈ s, (U p)^2 ≤ (if p=3 then 2 else 1)*(R p)^3)
    (N : n=m*(∏ p ∈ s,U p)) (A : a=b*(∏ p ∈ s,R p))
    (ok : check gs m b = true) : passes n a = true := by
  classical
  induction gs generalizing s m b with
  | nil =>
    have emp : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨g,hg,_⟩ := cover p hp
      simp at hg)
    simp [emp] at N A
    simpa [N,A,check] using ok
  | cons g gs ih =>
    rw [List.pairwise_cons] at ordered
    have bounds (p : ℕ) (hp : p∈s) :
        (b*R p)^3 ≤ 18*(m*U p)^2 := by
      let t := s.erase p
      have sub : t ⊆ s := Finset.erase_subset _ _
      have N' : n=(m*U p)*(∏ q ∈ t,U q) := by rw [N,mul_assoc,Finset.mul_prod_erase s U hp]
      have A' : a=(b*R p)*(∏ q ∈ t,R q) := by rw [A,mul_assoc,Finset.mul_prod_erase s R hp]
      have tail := prod_bound t U R (fun q hq => localBound q (sub hq))
      have size' := size
      rw [N',A'] at size'
      exact prefix_bound (Finset.prod_pos (fun q hq => pos q (sub hq))) tail size'
    rw [check_cons] at ok
    split at ok
    · rename_i cutoff
      have emp : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        obtain ⟨h,hh,eq,_⟩ := cover p hp
        have le : g.1 ≤ p := by
          rcases List.mem_cons.mp hh with rfl|hh
          · exact eq.le
          · exact (ordered.1 h hh).trans_eq eq
        obtain ⟨up,pu,lin⟩ := linear p hp
        exact (not_lt_of_ge ((Nat.mul_le_mul_right (b^3) (le.trans pu)).trans
          (next_bound up lin (bounds p hp)))) cutoff)
      simp [emp] at N A
      simpa [N,A] using ok
    rename_i cutoff
    obtain ⟨skip,take⟩ := Bool.and_eq_true_iff.mp ok
    by_cases used : g.1 ∈ s ∧ (U g.1,R g.1)∈g.2
    · let t := s.erase g.1
      have sub : t ⊆ s := Finset.erase_subset _ _
      have cov : ∀ p ∈ t, ∃ h ∈ gs, h.1=p ∧ (U p,R p)∈h.2 := by
        intro p hp
        obtain ⟨h,hh,eq,mem⟩ := cover p (sub hp)
        rcases List.mem_cons.mp hh with rfl|hh
        · exact False.elim ((Finset.mem_erase.mp hp).1 eq.symm)
        · exact ⟨h,hh,eq,mem⟩
      have N' : n=(m*U g.1)*(∏ p ∈ t,U p) := by
        rw [N,mul_assoc,Finset.mul_prod_erase s U used.1]
      have A' : a=(b*R g.1)*(∏ p ∈ t,R p) := by
        rw [A,mul_assoc,Finset.mul_prod_erase s R used.1]
      have guard := bounds g.1 used.1
      have branch := List.all_eq_true.mp take _ used.2
      have accept : check gs (m*U g.1) (b*R g.1)=true := by
        simpa [not_lt_of_ge guard] using branch
      exact ih ordered.2 t _ _ cov (fun p hp => pos p (sub hp)) (fun p hp => linear p (sub hp))
        (fun p hp => localBound p (sub hp)) N' A' accept
    · apply ih ordered.2 s m b _ pos linear localBound N A skip
      intro p hp
      obtain ⟨h,hh,eq,mem⟩ := cover p hp
      rcases List.mem_cons.mp hh with rfl|hh
      · subst p
        exact False.elim (used ⟨hp,mem⟩)
      · exact ⟨h,hh,eq,mem⟩

end OrdowskiFinite

namespace OrdowskiFinite

/- The table is checked against its defining formula in the kernel. Splitting at the
first two primes bounds peak memory for each subsequent closed computation. -/
private def tableTail : List Group := [
  (7, [(7, 4), (49, 22), (343, 151)]),
  (11, [(11, 6), (121, 56)]),
  (13, [(13, 7), (169, 79)]),
  (17, [(17, 9), (289, 137)]),
  (19, [(19, 10), (361, 172)]),
  (23, [(23, 12)]),
  (29, [(29, 15)]),
  (31, [(31, 16)]),
  (37, [(37, 19)]),
  (41, [(41, 21)]),
  (43, [(43, 22)]),
  (47, [(47, 24)]),
  (53, [(53, 27)]),
  (59, [(59, 30)]),
  (61, [(61, 31)]),
  (67, [(67, 34)]),
  (71, [(71, 36)]),
  (73, [(73, 37)]),
  (79, [(79, 40)]),
  (83, [(83, 42)]),
  (89, [(89, 45)]),
  (97, [(97, 49)]),
  (101, [(101, 51)]),
  (103, [(103, 52)]),
  (107, [(107, 54)]),
  (109, [(109, 55)]),
  (113, [(113, 57)]),
  (127, [(127, 64)]),
  (131, [(131, 66)]),
  (137, [(137, 69)]),
  (139, [(139, 70)]),
  (149, [(149, 75)]),
  (151, [(151, 76)]),
  (157, [(157, 79)]),
  (163, [(163, 82)]),
  (167, [(167, 84)]),
  (173, [(173, 87)]),
  (179, [(179, 90)]),
  (181, [(181, 91)]),
  (191, [(191, 96)]),
  (193, [(193, 97)]),
  (197, [(197, 99)]),
  (199, [(199, 100)]),
  (211, [(211, 106)]),
  (223, [(223, 112)]),
  (227, [(227, 114)]),
  (229, [(229, 115)]),
  (233, [(233, 117)]),
  (239, [(239, 120)]),
  (241, [(241, 121)]),
  (251, [(251, 126)]),
  (257, [(257, 129)]),
  (263, [(263, 132)]),
  (269, [(269, 135)]),
  (271, [(271, 136)]),
  (277, [(277, 139)]),
  (281, [(281, 141)]),
  (283, [(283, 142)]),
  (293, [(293, 147)]),
  (307, [(307, 154)]),
  (311, [(311, 156)]),
  (313, [(313, 157)]),
  (317, [(317, 159)]),
  (331, [(331, 166)]),
  (337, [(337, 169)]),
  (347, [(347, 174)]),
  (349, [(349, 175)]),
  (353, [(353, 177)]),
  (359, [(359, 180)]),
  (367, [(367, 184)]),
  (373, [(373, 187)]),
  (379, [(379, 190)]),
  (383, [(383, 192)]),
  (389, [(389, 195)]),
  (397, [(397, 199)]),
  (401, [(401, 201)]),
  (409, [(409, 205)]),
  (419, [(419, 210)]),
  (421, [(421, 211)]),
  (431, [(431, 216)]),
  (433, [(433, 217)]),
  (439, [(439, 220)]),
  (443, [(443, 222)]),
  (449, [(449, 225)]),
  (457, [(457, 229)]),
  (461, [(461, 231)]),
  (463, [(463, 232)]),
  (467, [(467, 234)]),
  (479, [(479, 240)])]

private def afterThree : List Group := (5, [(5, 3), (25, 11), (125, 53)]) :: tableTail
private theorem table_correct : groups = (3, [(3, 2), (9, 4), (27, 11), (81, 31), (243, 92)]) :: afterThree := by
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_1_1 : check tableTail 1 1 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_5_3 : check tableTail 5 3 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_25_11 : check tableTail 25 11 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_125_53 : check tableTail 125 53 = true := by rfl

private theorem join_check_1_1_1 (xs : List Group)
    (h0 : check xs 1 1 = true)
    (h1 : check xs 5 3 = true)
    (h2 : check xs 25 11 = true)
    (h3 : check xs 125 53 = true)
    : check ((5, [(5, 3), (25, 11), (125, 53)]) :: xs) 1 1 = true := by
  norm_num [check_cons, List.all, h0, h1, h2, h3]

private theorem check_1_1_1 : check afterThree 1 1 = true :=
  join_check_1_1_1 tableTail check_2_1_1 check_2_5_3 check_2_25_11 check_2_125_53

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_3_2 : check tableTail 3 2 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_15_6 : check tableTail 15 6 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_75_22 : check tableTail 75 22 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_375_106 : check tableTail 375 106 = true := by rfl

private theorem join_check_1_3_2 (xs : List Group)
    (h0 : check xs 3 2 = true)
    (h1 : check xs 15 6 = true)
    (h2 : check xs 75 22 = true)
    (h3 : check xs 375 106 = true)
    : check ((5, [(5, 3), (25, 11), (125, 53)]) :: xs) 3 2 = true := by
  norm_num [check_cons, List.all, h0, h1, h2, h3]

private theorem check_1_3_2 : check afterThree 3 2 = true :=
  join_check_1_3_2 tableTail check_2_3_2 check_2_15_6 check_2_75_22 check_2_375_106

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_9_4 : check tableTail 9 4 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_45_12 : check tableTail 45 12 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_225_44 : check tableTail 225 44 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_1125_212 : check tableTail 1125 212 = true := by rfl

private theorem join_check_1_9_4 (xs : List Group)
    (h0 : check xs 9 4 = true)
    (h1 : check xs 45 12 = true)
    (h2 : check xs 225 44 = true)
    (h3 : check xs 1125 212 = true)
    : check ((5, [(5, 3), (25, 11), (125, 53)]) :: xs) 9 4 = true := by
  norm_num [check_cons, List.all, h0, h1, h2, h3]

private theorem check_1_9_4 : check afterThree 9 4 = true :=
  join_check_1_9_4 tableTail check_2_9_4 check_2_45_12 check_2_225_44 check_2_1125_212

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_27_11 : check tableTail 27 11 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_135_33 : check tableTail 135 33 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_675_121 : check tableTail 675 121 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_3375_583 : check tableTail 3375 583 = true := by rfl

private theorem join_check_1_27_11 (xs : List Group)
    (h0 : check xs 27 11 = true)
    (h1 : check xs 135 33 = true)
    (h2 : check xs 675 121 = true)
    (h3 : check xs 3375 583 = true)
    : check ((5, [(5, 3), (25, 11), (125, 53)]) :: xs) 27 11 = true := by
  norm_num [check_cons, List.all, h0, h1, h2, h3]

private theorem check_1_27_11 : check afterThree 27 11 = true :=
  join_check_1_27_11 tableTail check_2_27_11 check_2_135_33 check_2_675_121 check_2_3375_583

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_81_31 : check tableTail 81 31 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_405_93 : check tableTail 405 93 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_2025_341 : check tableTail 2025 341 = true := by rfl

private theorem join_check_1_81_31 (xs : List Group)
    (h0 : check xs 81 31 = true)
    (h1 : check xs 405 93 = true)
    (h2 : check xs 2025 341 = true)
    : check ((5, [(5, 3), (25, 11), (125, 53)]) :: xs) 81 31 = true := by
  norm_num [check_cons, List.all, h0, h1, h2]

private theorem check_1_81_31 : check afterThree 81 31 = true :=
  join_check_1_81_31 tableTail check_2_81_31 check_2_405_93 check_2_2025_341

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_243_92 : check tableTail 243 92 = true := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_2_1215_276 : check tableTail 1215 276 = true := by rfl

private theorem join_check_1_243_92 (xs : List Group)
    (h0 : check xs 243 92 = true)
    (h1 : check xs 1215 276 = true)
    : check ((5, [(5, 3), (25, 11), (125, 53)]) :: xs) 243 92 = true := by
  norm_num [check_cons, List.all, h0, h1]

private theorem check_1_243_92 : check afterThree 243 92 = true :=
  join_check_1_243_92 tableTail check_2_243_92 check_2_1215_276

private theorem join_check_0_1_1 (xs : List Group)
    (h0 : check xs 1 1 = true)
    (h1 : check xs 3 2 = true)
    (h2 : check xs 9 4 = true)
    (h3 : check xs 27 11 = true)
    (h4 : check xs 81 31 = true)
    (h5 : check xs 243 92 = true)
    : check ((3, [(3, 2), (9, 4), (27, 11), (81, 31), (243, 92)]) :: xs) 1 1 = true := by
  norm_num [check_cons, List.all, h0, h1, h2, h3, h4, h5]

private theorem check_0_1_1 : check ((3, [(3, 2), (9, 4), (27, 11), (81, 31), (243, 92)]) :: afterThree) 1 1 = true :=
  join_check_0_1_1 afterThree check_1_1_1 check_1_3_2 check_1_9_4 check_1_27_11 check_1_81_31 check_1_243_92

theorem checked : check groups 1 1 = true := by
  rw [table_correct]; exact check_0_1_1

end OrdowskiFinite

/-
For an odd modulus n, if either its square-residue count or the preceding
integer is a prime power, its Ordowski quotient cannot exceed four.
-/

open Finset OeisA224
namespace OrdowskiResult
open OrdowskiFinite OrdowskiCounts

theorem exclude_if_checked (verified : check groups 1 1 = true) {n k : ℕ} (hn : 2≤n) (odd : Odd n)
    (primePower : IsPrimePow (a n) ∨ IsPrimePow (a n-1)) (hk : 4<k) :
    n^2 ≠ a n*(a n-1)*k+1 := by
  intro eqn
  have nz : n≠0 := by omega
  have ha := OMA.R_OeisA224_conjecture_R2.two_le_a n hn
  have size := OrdowskiGap.small_ratio odd hn ha hk eqn primePower
  let s := n.primeFactors
  let U := fun p => p^(n.factorization p)
  let R := fun p => a (U p)
  have normN : n = ∏ p ∈ s,U p := Nat.prod_primeFactors_pow_factorization nz
  have normA : a n = ∏ p ∈ s,R p := prod_counts n nz
  have data (p : ℕ) (hp : p∈s) :
      p.Prime ∧ 3≤p ∧ 0<n.factorization p ∧ 0<R p ∧ U p ≤ 3*R p ∧
      (U p)^2 ≤ (if p=3 then 2 else 1)*(R p)^3 ∧ R p = countAt p (n.factorization p) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have ne : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat pd
    have po := pr.odd_of_ne_two ne
    have el := pr.factorization_pos_of_dvd nz pd
    have pl : 3≤p := by have := pr.two_le; omega
    refine ⟨pr,pl,el,?_⟩
    apply local_bounds pr pl el
    simpa only [←Nat.even_iff] using cleared p (n.factorization p) pr po
  have cover : ∀ p ∈ s, ∃ g ∈ groups, g.1=p ∧ (U p,R p)∈g.2 := by
    intro p hp
    obtain ⟨pr,po,ep,rp,lin,_,form⟩ := data p hp
    let t := s.erase p
    have sub : t ⊆ s := Finset.erase_subset _ _
    have tail := prod_bound t U R (fun q hq => (data q (sub hq)).2.2.2.2.2.1)
    have npart : n=U p*(∏ q ∈ t,U q) := normN.trans (Finset.mul_prod_erase s U hp).symm
    have apart : a n=R p*(∏ q ∈ t,R q) := normA.trans (Finset.mul_prod_erase s R hp).symm
    have reduced := size
    rw [apart,npart] at reduced
    have sm := prefix_bound (Finset.prod_pos (fun q hq => (data q (sub hq)).2.2.2.1)) tail reduced
    have cap := atom_bound (show 0<U p from pow_pos pr.pos _) lin sm
    rw [form]
    exact covered pr po ep cap
  have result := check_sound U R size groups groups_ordered s 1 1 cover
    (fun p hp => (data p hp).2.2.2.1)
    (fun p hp => ⟨pow_pos (data p hp).1.pos _,Nat.le_pow (data p hp).2.2.1,(data p hp).2.2.2.2.1⟩)
    (fun p hp => (data p hp).2.2.2.2.2.1)
    (by simpa using normN) (by simpa using normA) verified
  have tests := of_decide_eq_true result
  change (n^2-1)%(a n*(a n-1)) ≠ 0 ∨ n^2 ≤ 4*(a n*(a n-1))+1 at tests
  rcases tests with bad|low
  · apply bad
    rw [eqn,Nat.add_sub_cancel,Nat.mul_mod_right]
  · have weight : 0 < a n*(a n-1) := Nat.mul_pos (by omega) (by omega)
    nlinarith only [low,eqn,Nat.mul_lt_mul_of_pos_left hk weight]

end OrdowskiResult

theorem OMA.solution : OMA.R_OeisA224_conjecture_R2.H2 := by
  intro n k hn odd _ pp hk _ _
  exact OrdowskiResult.exclude_if_checked OrdowskiFinite.checked hn odd (Or.inr pp) hk
