import OMAReductions.R_mo_131973_R2
import Mathlib

/-!
# Self-power sums by multiplication in the prime field

The first block through 10000 is certified by computing each self-power
once, keeping the running sum and using zero as a permanent failure flag.
The four explicitly skipped odd moduli are proved composite.

For each remaining prime p take a primitive root g. Visit x=1,g,g²,...
modulo p. After i steps, with x=g^i and r its natural representative,
the coordinates y,z,a equal x^r, g^r and the sum of the first i visited
self-powers, each multiplied by the same nonzero d. For q=⌊gr/p⌋
the next representative is gr−pq. The identity w^p=w gives the carry
correction w^q. Rescaling avoids all inversions in the field.

H1 uses g=2, so q is a bit and no exponent exceeds four. H2 asks for
one primitive root on the remaining primes. All exponents in the step
are bounded by 2g, so taking a small root is useful. No bound on the
least primitive root or uniform speedup is assumed.

Parent https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-131973.R2.lean
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_131973_R2_H1_R1

open Finset

theorem certificate (h : ℕ) :
    let a := Nat.rec (motive := fun _ => ℕ) 1 (fun i s =>
      let p := 2*i+3
      let t := s+(2*i+2)^(2*i+2)
      if s=0 then 0 else
      if 1000<p ∧ p≠1577 ∧ p≠5873 ∧ p≠6639 ∧ p≠8579 ∧ t%p=0 then 0
      else t+p^p)
    a h ≠ 0 →
      a h = (∑ k ∈ Ico 1 (2*h+2), k^k) ∧
      ∀ p : ℕ, p.Prime → 1000<p → p≤2*h+2 → ¬p∣∑ k ∈ Ico 1 p, k^k := by
  intro a
  induction h with
  | zero =>
    intro _
    constructor
    · change 1 = ∑ k ∈ Ico 1 2, k^k
      rw [show Ico 1 2 = {1} by decide]
      simp
    · intro p hp h1 h2
      omega
  | succ h ih =>
    let p := 2*h+3
    let t := a h+(2*h+2)^(2*h+2)
    have step : a (h+1) = if a h=0 then 0 else
        if 1000<p ∧ p≠1577 ∧ p≠5873 ∧ p≠6639 ∧ p≠8579 ∧ t%p=0 then 0
        else t+p^p := by rfl
    rw [step]
    intro hn
    split_ifs at hn ⊢ with ha hd <;> try contradiction
    obtain ⟨hs,hold⟩ := ih ha
    have ht : t = ∑ k ∈ Ico 1 p, k^k := by
      unfold p
      rw [sum_Ico_succ_top (by omega),←hs]
    constructor
    · rw [show 2*(h+1)+2=p+1 by unfold p;omega,sum_Ico_succ_top (by unfold p;omega),←ht]
    · intro q hq h1 h2 he
      by_cases hsmall : q≤2*h+2
      · exact hold q hq h1 hsmall he
      have qodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      have qe : q=p := by unfold p;omega
      subst q
      rw [←ht] at he
      apply hd
      refine ⟨h1,?_,?_,?_,?_,Nat.dvd_iff_mod_eq_zero.mp he⟩ <;>
        intro eq <;> rw [eq] at hq <;> norm_num at hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem first_block : ∀ p : ℕ, p.Prime → 1000<p → p≤10000 →
    ¬ p∣∑ k ∈ Ico 1 p, k^k := by
  exact (certificate 4999 (by decide +kernel)).2

theorem generator (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    ∃ g : ℕ, 2≤g ∧ g<p ∧ orderOf (g:ZMod p)=p-1 := by
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  have h : orderOf (x:ZMod p)=p-1 := by
    rw [orderOf_units,hx,Nat.card_eq_fintype_card,ZMod.card_units]
  have nz : (x:ZMod p).val ≠ 0 := fun e => x.ne_zero ((ZMod.val_eq_zero _).mp e)
  have ne : (x:ZMod p).val ≠ 1 := by
    intro e
    have eq := ZMod.natCast_zmod_val (x:ZMod p)
    rw [e,Nat.cast_one] at eq
    rw [←eq,orderOf_one] at h
    omega
  exact ⟨(x:ZMod p).val,by omega,ZMod.val_lt _,by rwa [ZMod.natCast_zmod_val]⟩

theorem reorder {p : ℕ} [Fact p.Prime] (u : ZMod p) (hu : u≠0)
    (ho : orderOf u=p-1) :
    (∑ i ∈ range (p-1), (u^i)^(u^i).val) =
      ((∑ k ∈ Ico 1 p, k^k : ℕ) : ZMod p) := by
  let f := fun i : ℕ => (u^i).val
  have inj : Set.InjOn f ↑(range (p-1)) := by
    intro i hi j hj eq
    apply pow_injOn_Iio_orderOf (x:=u) _ _ (ZMod.val_injective p eq)
    · change i < orderOf u
      rw [ho]
      exact mem_range.mp hi
    · change j < orderOf u
      rw [ho]
      exact mem_range.mp hj
  have eq : (range (p-1)).image f = Ico 1 p := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      have nz : (u^i).val ≠ 0 := fun e => (pow_ne_zero i hu) ((ZMod.val_eq_zero _).mp e)
      exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr nz,ZMod.val_lt _⟩
    · rw [card_image_of_injOn inj, card_range,Nat.card_Ico]
  rw [←eq,sum_image inj,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [Nat.cast_pow,ZMod.natCast_zmod_val]

theorem carry {p : ℕ} [Fact p.Prime] (g : ℕ) (x w : ZMod p) :
    w^(g*x.val) = w^((g:ZMod p)*x).val * w^(g*x.val/p) := by
  have hx : ((g:ZMod p)*x).val + p*(g*x.val/p) = g*x.val := by
    have h := Nat.mod_add_div (g*x.val) p
    rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val] at h
    exact h
  calc
    _ = w^(((g:ZMod p)*x).val + p*(g*x.val/p)) := by rw [hx]
    _ = _ := by rw [pow_add,pow_mul,ZMod.pow_card]

theorem carry_small {p : ℕ} [Fact p.Prime] {g : ℕ} (hg : 0<g) (x : ZMod p) :
    g*x.val/p < g := by
  apply (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
  exact Nat.mul_lt_mul_of_pos_left x.val_lt hg

theorem update {p : ℕ} [Fact p.Prime] {g : ℕ} (hg : 0<g)
    (x d s : ZMod p) :
    let y := x^x.val*d
    let z := (g:ZMod p)^x.val*d
    let a := s*d
    let v := (g:ZMod p)*x
    let q := g*x.val/p
    let b := d^(2*g)*v^q
    ((y*z)^g=v^v.val*b ∧ (z*d)^g*x^q=(g:ZMod p)^v.val*b ∧
      (a+y)*d^(2*g-1)*v^q=(s+x^x.val)*b) := by
  intro y z a v q b
  have aux : ∀ w : ZMod p, (w^x.val)^g = w^v.val*w^q := by
    intro w
    rw [←pow_mul,Nat.mul_comm]
    exact carry g x w
  refine ⟨?_,?_,?_⟩
  · have h : y*z = v^x.val*d^2 := by
      unfold y z v
      rw [mul_pow]
      ring
    rw [h,mul_pow,aux,←pow_mul]
    unfold b
    ring
  · have h : z*d=(g:ZMod p)^x.val*d^2 := by unfold z;ring
    rw [h,mul_pow,aux,←pow_mul]
    unfold b v
    rw [mul_pow]
    ring
  · have h : a+y=(s+x^x.val)*d := by unfold a y;ring
    rw [h,mul_assoc _ d,←pow_succ',Nat.sub_add_cancel (by omega)]
    unfold b
    ring

theorem scan_iff {p g : ℕ} [Fact p.Prime] (hg : 0<g) (hgp : g<p)
    (ho : orderOf (g:ZMod p)=p-1) :
    let step := fun P : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p =>
      let (x,y,z,a,d) := P
      let v := (g:ZMod p)*x
      let q := g*x.val/p
      (v,(y*z)^g,(z*d)^g*x^q,(a+y)*d^(2*g-1)*v^q,d^(2*g)*v^q)
    let start : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p := (1,1,g,0,1)
    (step^[p-1] start).2.2.2.1 ≠ 0 ↔ ¬ p ∣ ∑ k ∈ Ico 1 p, k^k := by
  intro step start
  let G := (g:ZMod p)
  have nz : G ≠ 0 := by
    intro h
    have ht := (ZMod.val_eq_zero G).mpr h
    unfold G at ht
    rw [ZMod.val_natCast_of_lt hgp] at ht
    omega
  let S := fun j : ℕ => ∑ i ∈ range j, (G^i)^(G^i).val
  have inv (i : ℕ) : ∃ d : ZMod p, d≠0 ∧
      step^[i] start = (G^i,(G^i)^(G^i).val*d,G^(G^i).val*d,S i*d,d) := by
    induction i with
    | zero =>
      refine ⟨1,one_ne_zero,?_⟩
      simp [start,S,G,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
    | succ i ih =>
      obtain ⟨d,hd,hi⟩ := ih
      have hs : S (i+1) = S i + (G^i)^(G^i).val := sum_range_succ _ _
      let b := d^(2*g)*(G*G^i)^(g*(G^i).val/p)
      have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ hd)
        (pow_ne_zero _ (mul_ne_zero nz (pow_ne_zero _ nz)))
      refine ⟨b,hb,?_⟩
      rw [Function.iterate_succ_apply',hi,hs,pow_succ' G i]
      obtain ⟨h1,h2,h3⟩ := update hg (G^i) d (S i)
      exact Prod.ext rfl (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 rfl)))
  obtain ⟨d,hd,he⟩ := inv (p-1)
  rw [he]
  change S (p-1)*d ≠ 0 ↔ _
  unfold S
  rw [reorder G nz ho, ← ZMod.natCast_eq_zero_iff]
  simp [hd]

/-- When two generates the multiplicative group, a fixed small-power recurrence. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10000<p → p≤1000000 → orderOf (2:ZMod p)=p-1 →
    let g : ℕ := 2
    let step := fun P : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p =>
      let (x,y,z,a,d) := P
      let v := (g:ZMod p)*x
      let q := g*x.val/p
      (v,(y*z)^g,(z*d)^g*x^q,(a+y)*d^(2*g-1)*v^q,d^(2*g)*v^q)
    let start : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p := (1,1,g,0,1)
    (step^[p-1] start).2.2.2.1 ≠ 0

/-- For the other primes one may choose any convenient generator. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000<p → p≤1000000 → orderOf (2:ZMod p)≠p-1 →
    ∃ g : ℕ, 3≤g ∧ g<p ∧ orderOf (g:ZMod p)=p-1 ∧
    let step := fun P : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p =>
      let (x,y,z,a,d) := P
      let v := (g:ZMod p)*x
      let q := g*x.val/p
      (v,(y*z)^g,(z*d)^g*x^q,(a+y)*d^(2*g-1)*v^q,d^(2*g)*v^q)
    let start : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p := (1,1,g,0,1)
    (step^[p-1] start).2.2.2.1 ≠ 0

theorem converse (h : OMA.R_mo_131973_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro p hp hlo hhi h2
    let _ : Fact p.Prime := ⟨hp⟩
    have ho : orderOf ((2:ℕ):ZMod p)=p-1 := by simpa using h2
    exact (scan_iff (g:=2) (by decide) (by omega) ho).mpr (h p hp (by omega) hhi)
  · intro p hp hlo hhi h2
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨g,hg,hgp,ho⟩ := generator p (by omega)
    have h3 : 3≤g := by
      by_contra! bad
      obtain rfl : g=2 := by omega
      exact h2 (by simpa using ho)
    exact ⟨g,h3,hgp,ho,(scan_iff (by omega) hgp ho).mpr (h p hp (by omega) hhi)⟩

theorem main : H1 → H2 → OMA.R_mo_131973_R2.H1 := by
  intro h1 h2 p hp hlo hhi
  by_cases small : p≤10000
  · exact first_block p hp hlo small
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases two : orderOf (2:ZMod p)=p-1
  · have ho : orderOf ((2:ℕ):ZMod p)=p-1 := by simpa using two
    exact (scan_iff (g:=2) (by decide) (by omega) ho).mp (h1 p hp (by omega) hhi two)
  obtain ⟨g,hg,hgp,ho,hs⟩ := h2 p hp (by omega) hhi two
  exact (scan_iff (by omega) hgp ho).mp hs

end OMA.R_mo_131973_R2_H1_R1
