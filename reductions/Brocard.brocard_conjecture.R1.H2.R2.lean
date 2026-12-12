import OMAReductions.R_Brocard_brocard_conjecture_R1
import Mathlib

-- Reduction Brocard.brocard_conjecture.R1.H2.R2 of step Brocard.brocard_conjecture.R1.H2
-- Credit: @kumagi. Parent interval: @menelikbaye-digitalmethod.
-- The preceding R1 reduction by @galkatz373 uses a uniform upper bound on higher-power mass.

/-! Positivity of the von Mangoldt sum suffices unless the interval contains an
odd higher prime power. We bound the number of such intervals and give a second,
equivalent binomial-factor test indexed directly by those powers. -/
namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R2
open Finset ArithmeticFunction
open scoped Classical

private theorem locate {x y : ℕ} (hl : x*(x+1)<y) (hu : y<(x+1)^2) :
    y.sqrt = x :=
  le_antisymm (by have := Nat.sqrt_lt'.mpr hu;omega) (Nat.le_sqrt'.mpr (by nlinarith))

private theorem odd_exponent {p e x : ℕ} (lo : x*(x+1)<p^e) (hi : p^e<(x+1)^2) :
    e%2=1 := by
  by_contra h
  have he : e=e/2*2 := by omega
  have eq : p^e = (p^(e/2))^2 := by rw [←pow_mul,←he]
  have loc := locate lo hi
  rw [eq,Nat.sqrt_eq'] at loc
  rw [eq,loc] at lo
  nlinarith

/-- The bit after the integer part of the square root detects precisely the desired half. -/
theorem upper_bit (y : ℕ) : (4*y).sqrt = 2*y.sqrt+1 ↔ y.sqrt*(y.sqrt+1)<y := by
  have h := Nat.sqrt_lt'.mp (Nat.lt_succ_self y.sqrt)
  constructor
  · intro e
    have hle : (2*y.sqrt+1)^2 ≤ 4*y := Nat.le_sqrt'.mp e.ge
    nlinarith
  · intro lo
    apply le_antisymm
    · have hu : (4*y).sqrt < 2*y.sqrt+2 := Nat.sqrt_lt'.mpr (by nlinarith)
      omega
    · apply Nat.le_sqrt'.mpr
      nlinarith

/-- For a prime q greater than half the last integer in the interval, q divides the
binomial coefficient exactly when q itself is in the interval. -/
theorem large_divisor {x q : ℕ} (hx : 2 ≤ x) (hq : q.Prime)
    (large : (x+1)^2-1 < 2*q) :
    q ∣ ((x+1)^2-1).choose x ↔ x*(x+1)<q ∧ q<(x+1)^2 := by
  let u := (x+1)^2-1
  have hu : u=x*(x+1)+x := by dsimp [u];rw [show (x+1)^2=x*(x+1)+x+1 by ring];omega
  have hu' : (x+1)^2=u+1 := by rw [hu];ring
  have hxq : x<q := by change u<2*q at large;rw [hu] at large;nlinarith
  have hp : q ∣ u.choose x ↔ q ∣ u.descFactorial x := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,hq.dvd_mul,hq.dvd_factorial]
    omega
  change q ∣ u.choose x ↔ _
  rw [hp,Nat.descFactorial_eq_prod_range,hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i,hi,d⟩
    have hil := Finset.mem_range.mp hi
    obtain ⟨k,hk⟩ := d
    have hpos : 0 < u-i := by omega
    have hlt : u-i < 2*q := lt_of_le_of_lt (Nat.sub_le _ _) large
    have one : k=1 := by
      by_contra hn
      have kl : 2≤k := by rcases k with _|k <;> simp_all <;> omega
      have := Nat.mul_le_mul_left q kl
      omega
    rw [one,mul_one] at hk
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨u-q,Finset.mem_range.mpr (by omega),by rw [show u-(u-q)=q by omega]⟩

private theorem power_code {h e p v : ℕ} (hh : 0<h) (he : h≤e) (hp : p.Prime)
    (cap : p^e<v^h) :
    ∃ a ∈ range v, ∃ r ∈ range h, p^e=a^h*a.minFac^r := by
  have hk : e/h≠0 := by have := (Nat.le_div_iff_mul_le hh).2 (by simpa using he : 1*h≤e);omega
  have hmult := Nat.div_mul_le_self e h
  have hpow : (p^(e/h))^h < v^h := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hp.pos hmult).trans_lt cap
  refine ⟨p^(e/h),mem_range.mpr (by by_contra! ha;exact (not_le.mpr hpow) (Nat.pow_le_pow_left ha h)),
    e%h,mem_range.mpr (Nat.mod_lt _ hh),?_⟩
  rw [hp.pow_minFac hk,←pow_mul,←pow_add,Nat.div_add_mod' e h]

/-- With X² ≤ A³ and X² ≤ B⁵, at most π(A−1)+5B indices x<X
contain a composite prime power. Cubes are counted by their prime bases.
All larger odd exponents are packed in a rectangle of width five. -/
theorem exceptional_count (X A B : ℕ) (ha : X^2≤A^3) (hb : X^2≤B^5) :
    ((range X).filter (fun x => ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ x*(x+1)<p^e ∧ p^e<(x+1)^2)).card
      ≤ A.primesBelow.card+5*B := by
  let cubes := A.primesBelow.image (fun p => (p^3).sqrt)
  let rect := (range B) ×ˢ (range 5)
  let higher := rect.image (fun z : ℕ × ℕ => (z.1^5*z.1.minFac^z.2).sqrt)
  have sub : ((range X).filter (fun x => ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ x*(x+1)<p^e ∧ p^e<(x+1)^2)) ⊆ cubes ∪ higher := by
    intro x hx
    obtain ⟨hx, p,e,hp,he,lo,hi⟩ := mem_filter.mp hx
    have cap := hi.trans_le (Nat.pow_le_pow_left (mem_range.mp hx) 2)
    have loc := locate lo hi
    have odd := odd_exponent lo hi
    by_cases h3 : e=3
    · subst e
      have ltA : p<A := by by_contra! h;exact (not_le.mpr (cap.trans_le ha)) (Nat.pow_le_pow_left h 3)
      exact mem_union_left _ (mem_image.mpr ⟨p,by simp [Nat.primesBelow,hp,ltA],loc⟩)
    · obtain ⟨a,ha',r,hr,eq⟩ := power_code (by decide : 0<5) (by omega : 5≤e) hp (cap.trans_le hb)
      exact mem_union_right _ (mem_image.mpr ⟨(a,r),mem_product.mpr ⟨ha',hr⟩,eq ▸ loc⟩)
  calc
    _ ≤ (cubes ∪ higher).card := card_le_card sub
    _ ≤ cubes.card+higher.card := card_union_le _ _
    _ ≤ A.primesBelow.card+rect.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [rect,Nat.mul_comm]

/-- The exceptional indices have natural density zero, uniformly beyond an explicit cutoff. -/
theorem density_zero (k X : ℕ) (bound : (4*(6*(k+1))^2+1)*(6*(k+1))≤X) :
    k*((range X).filter (fun x => ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ x*(x+1)<p^e ∧ p^e<(x+1)^2)).card ≤ X := by
  let c := 6*(k+1)
  let t := X/c
  have hc : 0<c := by dsimp [c];omega
  have ht : 4*c^2+1≤t := (Nat.le_div_iff_mul_le hc).mpr bound
  have hu : X<(t+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self t)
  have h1 : t+1 ≤ 2*t := by omega
  have h2 : X ≤ (2*c)*t := by
    have := Nat.mul_le_mul_right c h1
    nlinarith
  have h3 : X^2 ≤ t^3 := calc
    X^2 ≤ ((2*c)*t)^2 := Nat.pow_le_pow_left h2 2
    _ = (4*c^2)*t^2 := by ring
    _ ≤ t*t^2 := Nat.mul_le_mul_right _ (by omega)
    _ = t^3 := by ring
  have h5 : X^2 ≤ t^5 := h3.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have count := exceptional_count X t t h3 h5
  have pc : t.primesBelow.card≤t := by
    rw [Nat.primesBelow_eq_filter_range]
    exact (card_filter_le _ _).trans_eq (card_range _)
  calc
    _ ≤ k*(6*t) := Nat.mul_le_mul_left k (by omega)
    _ ≤ t*c := by dsimp [c];nlinarith
    _ ≤ X := Nat.div_mul_le_self X c

/-- Away from the exceptional indices, positive prime-power mass is equivalent to
a prime witness; this uses no estimate for primes in short intervals. -/
theorem positive_iff_prime {x : ℕ}
    (clean : ¬ ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ x*(x+1)<p^e ∧ p^e<(x+1)^2) :
    (0 < ∑ m ∈ Ioo (x*(x+1)) ((x+1)^2), Λ m) ↔
      ∃ q : ℕ, q.Prime ∧ x*(x+1)<q ∧ q<(x+1)^2 := by
  rw [sum_pos_iff_of_nonneg (fun _ _ => vonMangoldt_nonneg)]
  constructor
  · rintro ⟨y,hy,pos⟩
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_pos_iff.mp pos)
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hy
    have one : e=1 := by by_contra ne;exact clean ⟨p,e,hp,by omega,lo,hi⟩
    simpa [one] using (show ∃ q : ℕ, q.Prime ∧ x*(x+1)<q^e ∧ q^e<(x+1)^2 from ⟨p,hp,lo,hi⟩)
  · rintro ⟨p,hp,lo,hi⟩
    exact ⟨p,mem_Ioo.mpr ⟨lo,hi⟩,vonMangoldt_pos_iff.mpr hp.isPrimePow⟩

/-- Every upper half has positive von Mangoldt mass. -/
def H1 : Prop := ∀ x : ℕ, 2≤x → 0 < ∑ m ∈ Ioo (x*(x+1)) ((x+1)^2), Λ m

/-- Only odd higher prime powers whose doubled square root has odd integer part
require this large-prime-factor test. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 3≤e → e%2=1 →
    let y := p^e
    let x := y.sqrt
    (4*y).sqrt=2*x+1 → ∃ q : ℕ, q.Prime ∧ (x+1)^2-1<2*q ∧ q ∣ ((x+1)^2-1).choose x

theorem necessary (parent : OMA.R_Brocard_brocard_conjecture_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro x hx
    obtain ⟨p,hp,lo,hi⟩ := parent x hx
    exact (sum_pos_iff_of_nonneg (fun _ _ => vonMangoldt_nonneg)).mpr
      ⟨p,mem_Ioo.mpr ⟨lo,hi⟩,vonMangoldt_pos_iff.mpr hp.isPrimePow⟩
  · intro p e hp he _;dsimp only
    intro _
    let x := (p^e).sqrt
    have p2 := hp.two_le
    have hlow : 4≤p^e := calc
      4 ≤ p^2 := by nlinarith
      _ ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
    have hx : 2≤x := Nat.le_sqrt'.mpr hlow
    obtain ⟨q,hq,lo,hi⟩ := parent x hx
    have hlarge : (x+1)^2-1<2*q := by
      have : (x+1)^2 < 2*q := by nlinarith
      omega
    exact ⟨q,hq,hlarge,(large_divisor hx hq hlarge).mpr ⟨lo,hi⟩⟩

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1.H2 := by
  intro mass large x hx
  obtain ⟨y,hy,hypos⟩ := (sum_pos_iff_of_nonneg (fun _ _ => vonMangoldt_nonneg)).mp (mass x hx)
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hy
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_pos_iff.mp hypos)
  by_cases one : e=1
  · subst e;simp only [pow_one] at lo hi;exact ⟨p,hp,lo,hi⟩
  · have odd := odd_exponent lo hi
    have loc := locate lo hi
    have bit := (upper_bit _).mpr (loc.symm ▸ lo)
    obtain ⟨q,hq,big,dvd⟩ := large p e hp (by omega) odd bit
    rw [loc] at big dvd
    exact ⟨q,hq,(large_divisor hx hq big).mp dvd⟩

end OMA.R_Brocard_brocard_conjecture_R1_H2_R2
