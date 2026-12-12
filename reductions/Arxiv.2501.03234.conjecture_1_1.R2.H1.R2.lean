import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2
import Mathlib
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! For the upper block of the prime theta sum of Berndt, Bhat, Meyer, Xie and Zaharescu, arXiv:2501.03234. Reflection and doubling convert alternating floors into the signed excess of products in the outside quarters modulo p. Unordered unequal products account for the entire remaining double sum. The diagonal is evaluated exactly for every odd prime. Credit: @ordinarybob. -/

open Finset
namespace OMA.ThetaQuarter


lemma sum_split (p : ℕ) (odd : Odd p) (f : ℕ → ℤ) :
    (∑ a ∈ (fun (p : ℕ) => Ico 1 p) p, f a) = ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (f (2*t)+f (p-2*t)) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let allR (p : ℕ) := Ico 1 p
  change (∑ a ∈ allR p, f a) = ∑ t ∈ half p, (f (2*t)+f (p-2*t))
  obtain ⟨k,hk⟩ := odd
  let E := (allR p).filter (fun a => a%2=0)
  let O := (allR p).filter (fun a => ¬ a%2=0)
  have es : ∑ a ∈ E, f a = ∑ t ∈ half p, f (2*t) := by
    symm
    refine Finset.sum_bij' (fun t _ => 2*t) (fun a _ => a/2) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [half,mem_Icc] at ht; simp only [E,allR,mem_filter,mem_Ico]; omega
    · intro a ha; simp only [E,allR,mem_filter,mem_Ico] at ha; simp only [half,mem_Icc]; omega
    · intro t ht; omega
    · intro a ha; simp only [E,allR,mem_filter,mem_Ico] at ha; omega
    · intros; rfl
  have os : ∑ a ∈ O, f a = ∑ t ∈ half p, f (p-2*t) := by
    symm
    refine Finset.sum_bij' (fun t _ => p-2*t) (fun a _ => (p-a)/2) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [half,mem_Icc] at ht; simp only [O,allR,mem_filter,mem_Ico]; omega
    · intro a ha; simp only [O,allR,mem_filter,mem_Ico] at ha; simp only [half,mem_Icc]; omega
    · intro t ht; simp only [half,mem_Icc] at ht; omega
    · intro a ha; simp only [O,allR,mem_filter,mem_Ico] at ha; omega
    · intros; rfl
  rw [Finset.sum_add_distrib,←es,←os]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma sum_halves (p : ℕ) (odd : Odd p) (f : ℕ → ℤ) :
    (∑ a ∈ (fun (p : ℕ) => Ico 1 p) p, f a) = ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (f t+f (p-t)) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let allR (p : ℕ) := Ico 1 p
  change (∑ a ∈ allR p, f a) = ∑ t ∈ half p, (f t+f (p-t))
  obtain ⟨k,hk⟩ := odd
  let L := (allR p).filter (fun a => a≤p/2)
  let U := (allR p).filter (fun a => ¬ a≤p/2)
  have ls : L=half p := by ext t; simp only [L,allR,half,mem_Ico,mem_filter,mem_Icc]; omega
  have us : ∑ a ∈ U, f a = ∑ t ∈ half p, f (p-t) := by
    symm
    refine Finset.sum_bij' (fun t _ => p-t) (fun a _ => p-a) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [half,mem_Icc] at ht; simp only [U,allR,mem_filter,mem_Ico]; omega
    · intro a ha; simp only [U,allR,mem_filter,mem_Ico] at ha; simp only [half,mem_Icc]; omega
    · intro t ht; simp only [half,mem_Icc] at ht; omega
    · intro a ha; simp only [U,allR,mem_filter,mem_Ico] at ha; omega
    · intros; rfl
  rw [Finset.sum_add_distrib,←us,←ls]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma upper_bias (p : ℕ) (odd : Odd p) (hp : 2 < p) (g : ℕ → ℤ)
    (refl : ∀ a ∈ (fun (p : ℕ) => Ico 1 p) p, g (p-a) = -g a) :
    2*(∑ a ∈ (fun (p : ℕ) => (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)) p, g a) = -(∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (g t + g (2*t))) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let allR (p : ℕ) := Ico 1 p
  let upper (p : ℕ) := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  change 2*(∑ a ∈ upper p, g a) = -(∑ t ∈ half p, (g t + g (2*t)))
  obtain ⟨k,hk⟩ := odd
  let f := fun a : ℕ => if a%2=0 then g a else 0
  let b := fun a : ℕ => if a%2=0 then g a else -g a
  have ev : (∑ a ∈ allR p, f a) = ∑ t ∈ half p, g (2*t) := by
    rw [sum_split p ⟨k,hk⟩]
    apply sum_congr rfl
    intro t ht
    simp only [half,mem_Icc] at ht
    simp [f, show (p-2*t)%2 ≠ 0 by omega]
  have bal : (∑ a ∈ allR p, f a) = ∑ t ∈ half p, b t := by
    rw [sum_halves p ⟨k,hk⟩]; apply sum_congr rfl
    intro t ht; simp only [half,mem_Icc] at ht
    have ht' : t ∈ allR p := by simp only [allR,mem_Ico]; omega
    rw [show f (p-t) = (if (p-t)%2=0 then -g t else 0) by simp [f,refl t ht']]
    by_cases par : t%2=0
    · simp [f,b,par,show (p-t)%2≠0 by omega]
    · simp [f,b,par,show (p-t)%2=0 by omega]
  let E := (half p).filter (fun a => a%2=0)
  have up : (∑ a ∈ upper p, g a) = ∑ a ∈ E, -g a := by
    symm
    refine Finset.sum_bij' (fun a _ => p-a) (fun a _ => p-a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [E,half,mem_filter,mem_Icc] at ha
      simp only [upper,mem_filter,mem_Ico,Nat.odd_iff]; omega
    · intro a ha; simp only [upper,mem_filter,mem_Ico,Nat.odd_iff] at ha
      simp only [E,half,mem_filter,mem_Icc]; omega
    · intro a ha; simp only [E,half,mem_filter,mem_Icc] at ha; omega
    · intro a ha; simp only [upper,mem_filter,mem_Ico] at ha; omega
    · intro a ha; symm; apply refl; simp only [E,half,mem_Icc,mem_filter] at ha; simp only [allR,mem_Ico]; omega
  rw [up,Finset.sum_neg_distrib,Finset.sum_add_distrib,←ev,bal,←Finset.sum_add_distrib]
  change 2*(-(∑ a ∈ (half p).filter (fun a => a%2=0), g a)) = _
  rw [Finset.sum_filter, mul_neg,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases h : a%2=0 <;> simp [b,h] <;> ring

end OMA.ThetaQuarter

open Finset
namespace OMA.ThetaQuarter


lemma double_sign (p x : ℕ) (odd : Odd p) :
    (fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p x + (fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p (2*x) = 2*(fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p x := by
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  change sign p x + sign p (2*x) = 2*quarter p x
  obtain ⟨k,hk⟩ := odd
  have hpos : 0<p := by omega
  have hl := Nat.mod_lt x hpos
  have md : (2*x)%p = (2*(x%p))%p := by rw [Nat.mul_mod_mod]
  unfold sign quarter
  rw [md]
  by_cases h : 2*(x%p)<p
  · rw [Nat.mod_eq_of_lt h]
    by_cases hq : 4*(x%p)<p <;>
      simp [h,hq,show ¬3*p<4*(x%p) by omega,show 2*(2*(x%p))=4*(x%p) by omega]
  · rw [Nat.mod_eq_sub_mod (by omega : p≤2*(x%p)), Nat.mod_eq_of_lt (by omega : 2*(x%p)-p < p)]
    by_cases hq : 3*p<4*(x%p)
    · simp [h,hq,show ¬4*(x%p)<p by omega,show ¬ 2*(2*(x%p)-p)<p by omega]
    · simp [h,hq,show ¬4*(x%p)<p by omega,show 2*(2*(x%p)-p)<p by omega]

lemma prime_product_nonzero (p a t : ℕ) (prime : p.Prime) (ha : 0<a ∧ a<p) (ht : 0<t ∧ t<p) :
    0<a*t%p := by
  by_contra! bad
  rcases prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (by omega : a*t%p=0)) with h|h
  · have := Nat.le_of_dvd ha.1 h; omega
  · have := Nat.le_of_dvd ht.1 h; omega

lemma sum_of_residues (p x y n : ℕ) (hp : 0<p) (hx : 0<x%p) (eq : x+y=p*n) :
    x%p+y%p=p := by
  have z : (x%p+y%p)%p=0 := by rw [← Nat.add_mod,eq,Nat.mul_mod_right]
  have lx := Nat.mod_lt x hp
  have ly := Nat.mod_lt y hp
  by_cases lt : x%p+y%p<p
  · rw [Nat.mod_eq_of_lt lt] at z; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at z; omega

lemma sign_reflect (p a t : ℕ) (prime : p.Prime) (odd : Odd p)
    (ha : 0<a ∧ a<p) (ht : 0<t ∧ t<p) :
    (fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p ((p-a)*t) = -(fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p (a*t) := by
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  change sign p ((p-a)*t) = -sign p (a*t)
  have eq : a*t+(p-a)*t=p*t := by rw [←add_mul]; congr 1; omega
  have e := sum_of_residues p _ _ t prime.pos (prime_product_nonzero p a t prime ha ht) eq
  obtain ⟨k,hk⟩ := odd
  unfold sign
  by_cases h : 2*((a*t)%p)<p
  · simp [h,show ¬2*((p-a)*t%p)<p by omega]
  · simp [h,show 2*((p-a)*t%p)<p by omega]

lemma doubled_exponent (p x : ℕ) (hp : 0<p) :
    (-1:ℤ)^(2*x/p)=(fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p x := by
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  change (-1:ℤ)^(2*x/p)=sign p x
  have e : 2*x = 2*(x%p)+p*(2*(x/p)) := by
    have h := Nat.div_add_mod x p; nlinarith
  rw [e,Nat.add_mul_div_left _ _ hp,pow_add,pow_mul]
  norm_num
  unfold sign
  by_cases h : 2*(x%p)<p
  · simp [h,Nat.div_eq_of_lt h]
  · have h1 : 2*(x%p)/p=1 := by
      have lt := Nat.mod_lt x hp
      apply Nat.div_eq_of_lt_le <;> omega
    simp [h,h1]

lemma exponent_reflect (p a j : ℕ) (prime : p.Prime) (oddA : Odd a)
    (ha : 0<a ∧ a<p) (hj : 0<j ∧ j<p) :
    (-1:ℤ)^(a*(p-j)/p) = (-1:ℤ)^(a*j/p) := by
  have eq : a*j+a*(p-j)=p*a := by rw [←mul_add]; rw [show j+(p-j)=p by omega,mul_comm]
  have r := sum_of_residues p _ _ a prime.pos (prime_product_nonzero p a j prime ha hj) eq
  have x := Nat.div_add_mod (a*j) p
  have y := Nat.div_add_mod (a*(p-j)) p
  have qa : p*(a*j/p + a*(p-j)/p + 1)=p*a := by nlinarith only [x,y,r,eq]
  have qa' := Nat.eq_of_mul_eq_mul_left prime.pos qa
  obtain ⟨k,hk⟩ := oddA
  rw [neg_one_pow_eq_pow_mod_two (n:=a*(p-j)/p), neg_one_pow_eq_pow_mod_two (n:=a*j/p)]
  congr 1
  omega

end OMA.ThetaQuarter

open Finset
namespace OMA.ThetaQuarter


lemma odd_row (p a : ℕ) (prime : p.Prime) (odd : Odd p) (oddA : Odd a)
    (ha : 0<a ∧ a<p) :
    (∑ j ∈ Ico 1 p, (-1:ℤ)^(a*j/p)) = 2*∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p (a*t) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let allR (p : ℕ) := Ico 1 p
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  change (∑ j ∈ Ico 1 p, (-1:ℤ)^(a*j/p)) = 2*∑ t ∈ half p, sign p (a*t)
  rw [Finset.mul_sum]
  change (∑ j ∈ allR p, (-1:ℤ)^(a*j/p)) = _
  rw [sum_split p odd]; apply sum_congr rfl
  intro t ht
  simp only [half,mem_Icc] at ht
  have hp := prime.pos
  have hh : 0<2*t ∧ 2*t<p := by obtain ⟨k,hk⟩ := odd; omega
  rw [exponent_reflect p a (2*t) prime oddA ha hh,show a*(2*t)=2*(a*t) by ring,doubled_exponent p _ hp]
  ring

theorem first_block_identity (p : ℕ) (prime : p.Prime) (hp : 2<p) :
    (∑ a ∈ (fun (p : ℕ) => (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)) p, ∑ j ∈ Ico 1 p, (-1:ℤ)^(a*j/p)) = -2*(fun (p : ℕ) => (∑ b ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (b*t) : ℤ)) p := by
  let half (p : ℕ) := Icc 1 (p/2)
  let allR (p : ℕ) := Ico 1 p
  let upper (p : ℕ) := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let bias (p : ℕ) : ℤ := ∑ b ∈ half p, ∑ t ∈ half p, quarter p (b*t)
  change (∑ a ∈ upper p, ∑ j ∈ Ico 1 p, (-1:ℤ)^(a*j/p)) = -2*bias p
  have odd := prime.odd_of_ne_two (by omega)
  let g := fun a => ∑ t ∈ half p, sign p (a*t)
  have refl : ∀ a ∈ allR p, g (p-a) = -g a := by
    intro a ha; simp only [allR,mem_Ico] at ha
    dsimp only [g]; rw [←Finset.sum_neg_distrib]; apply sum_congr rfl
    intro t ht; simp only [half,mem_Icc] at ht
    apply sign_reflect p a t prime odd <;> omega
  have row : ∀ a ∈ upper p, (∑ j ∈ Ico 1 p, (-1:ℤ)^(a*j/p))=2*g a := by
    intro a ha; simp only [upper,mem_filter,mem_Ico] at ha
    exact odd_row p a prime odd ha.2.1 ⟨by omega,ha.1.2⟩
  rw [sum_congr rfl row,←Finset.mul_sum,upper_bias p odd hp g refl]
  have total : (∑ t ∈ half p, (g t+g (2*t)))=2*bias p := by
    unfold bias; rw [Finset.mul_sum]; apply sum_congr rfl
    intro t ht; dsimp only [g]; rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply sum_congr rfl; intro a ha
    rw [show 2*t*a=2*(t*a) by ring]
    exact double_sign p (t*a) odd
  rw [total]; ring

end OMA.ThetaQuarter

open Finset
namespace OMA.ThetaQuarter


lemma field_sum_half (p : ℕ) [Fact p.Prime] (hp : 2<p) (f : ZMod p → ℤ) (zero : f 0=0) :
    (∑ x : ZMod p, f x) = ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (f t+f (-(t:ZMod p))) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let allR (p : ℕ) := Ico 1 p
  change (∑ x : ZMod p, f x) = ∑ t ∈ half p, (f t+f (-(t:ZMod p)))
  have pp : Nat.Prime p := Fact.out
  have ppos := pp.pos
  have natSum : (∑ x : ZMod p, f x) = ∑ a ∈ range p, f (a:ZMod p) := by
    symm
    refine Finset.sum_bij' (fun a _ => (a:ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
    · simp
    · intro x _; simpa using x.val_lt
    · intro a ha; exact ZMod.val_natCast_of_lt (mem_range.mp ha)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intros; rfl
  have split : (∑ a ∈ range p, f (a:ZMod p)) = ∑ a ∈ allR p, f (a:ZMod p) := by
    rw [←Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0<p)]
    simp [zero,allR]
  rw [natSum,split,sum_halves p (pp.odd_of_ne_two (by omega))]
  apply sum_congr rfl; intro t ht
  have ht' : t≤p := by simp only [half,mem_Icc] at ht; omega
  simp [Nat.cast_sub ht',ZMod.natCast_self]

lemma field_weighted_squares (p : ℕ) [Fact p.Prime] (hp : 2<p) (f : ZMod p → ℤ) :
    (∑ t : ZMod p, f (t^2)) = ∑ x : ZMod p, (quadraticChar (ZMod p) x+1)*f x := by
  rw [←Finset.sum_fiberwise' univ (fun t : ZMod p => t^2) f]
  apply sum_congr rfl; intro x _
  rw [sum_const,nsmul_eq_mul]
  have h := quadraticChar_card_sqrts (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) x
  simpa only [Set.toFinset_ofPred] using congrArg (fun z : ℤ => z*f x) h

lemma scaled_squares (p : ℕ) [Fact p.Prime] (hp : 2<p) (c : ZMod p) (hc : c≠0)
    (f : ZMod p → ℤ) (zeroSum : ∑ x : ZMod p, f x=0) :
    (∑ t : ZMod p, f (c*t^2)) =
      quadraticChar (ZMod p) c * ∑ x : ZMod p, quadraticChar (ZMod p) x * f x := by
  let e := Equiv.mulLeft₀ c hc
  let χ := quadraticChar (ZMod p)
  have hsum (u : ZMod p → ℤ) : (∑ x : ZMod p, u (c*x)) = ∑ x, u x := Equiv.sum_comp e u
  rw [field_weighted_squares p hp (fun x => f (c*x))]
  change (∑ x : ZMod p, (χ x + 1)*f (c*x)) = _
  simp_rw [add_mul,one_mul]
  rw [sum_add_distrib,hsum f,zeroSum,add_zero,←hsum (fun x => χ x*f x),Finset.mul_sum]
  apply sum_congr rfl; intro x _
  change χ x * f (c*x) = χ c * (χ (c*x) * f (c*x))
  rw [map_mul]
  have sq : χ c * χ c=1 := by simpa [χ,pow_two] using quadraticChar_sq_one hc
  calc
    _ = (χ c*χ c)*(χ x*f (c*x)) := by rw [sq,one_mul]
    _ = _ := by ring

lemma field_half_values (p : ℕ) [Fact p.Prime] (hp : 2<p) (t : ℕ) (ht : t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p) :
    (fun {p : ℕ} (x : ZMod p) => (if x=0 then 0 else if 2*x.val<p then 1 else -1 : ℤ)) (t:ZMod p)=1 ∧ (fun {p : ℕ} (x : ZMod p) => (if x=0 then 0 else if 2*x.val<p then 1 else -1 : ℤ)) (-(t:ZMod p))= -1 := by
  let half (p : ℕ) := Icc 1 (p/2)
  let fieldSign {p : ℕ} (x : ZMod p) : ℤ := if x=0 then 0 else if 2*x.val<p then 1 else -1
  change fieldSign (t:ZMod p)=1 ∧ fieldSign (-(t:ZMod p))= -1
  have pp : p.Prime := Fact.out
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
  simp only [half,mem_Icc] at ht
  have vt : (t:ZMod p).val=t := ZMod.val_natCast_of_lt (by omega)
  have nt : (t:ZMod p) ≠ 0 := by intro z; rw [z,ZMod.val_zero] at vt; omega
  simp [fieldSign,nt,vt,ZMod.neg_val,show 2*t<p by omega,show ¬2*(p-t)<p by omega]

lemma fieldSign_weight (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (∑ x : ZMod p, (fun {p : ℕ} (x : ZMod p) => (if x=0 then 0 else if 2*x.val<p then 1 else -1 : ℤ)) x) = 0 ∧
    (∑ x : ZMod p, quadraticChar (ZMod p) x * (fun {p : ℕ} (x : ZMod p) => (if x=0 then 0 else if 2*x.val<p then 1 else -1 : ℤ)) x) =
      (1-quadraticChar (ZMod p) (-1)) * ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, quadraticChar (ZMod p) (t:ZMod p) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let fieldSign {p : ℕ} (x : ZMod p) : ℤ := if x=0 then 0 else if 2*x.val<p then 1 else -1
  change (∑ x : ZMod p, fieldSign x) = 0 ∧ (∑ x : ZMod p, quadraticChar (ZMod p) x * fieldSign x) = (1-quadraticChar (ZMod p) (-1)) * ∑ t ∈ half p, quadraticChar (ZMod p) (t:ZMod p)
  constructor
  · rw [field_sum_half p hp _ (by simp [fieldSign])]
    apply sum_eq_zero; intro t ht
    obtain ⟨l,r⟩ := field_half_values p hp t ht
    change fieldSign (t:ZMod p)=1 at l
    change fieldSign (-(t:ZMod p))= -1 at r
    rw [l,r]; norm_num
  · rw [field_sum_half p hp (fun x => quadraticChar (ZMod p) x*fieldSign x) (by simp [fieldSign]),Finset.mul_sum]
    apply sum_congr rfl; intro t ht
    obtain ⟨l,r⟩ := field_half_values p hp t ht
    change fieldSign (t:ZMod p)=1 at l
    change fieldSign (-(t:ZMod p))= -1 at r
    change quadraticChar (ZMod p) (t:ZMod p)*fieldSign (t:ZMod p) + quadraticChar (ZMod p) (-(t:ZMod p))*fieldSign (-(t:ZMod p)) = _
    rw [l,r,neg_eq_neg_one_mul (t:ZMod p),map_mul]
    ring

end OMA.ThetaQuarter

open Finset
namespace OMA.ThetaQuarter


theorem split_diagonal (p : ℕ) : (fun (p : ℕ) => (∑ b ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (b*t) : ℤ)) p = 2*(fun (p : ℕ) => (∑ a ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, ∑ b ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, if b<a then (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (a*b) else 0 : ℤ)) p+(fun (p : ℕ) => (∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (t*t) : ℤ)) p := by
  let half (p : ℕ) := Icc 1 (p/2)
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let bias (p : ℕ) : ℤ := ∑ b ∈ half p, ∑ t ∈ half p, quarter p (b*t)
  let diagonal (p : ℕ) : ℤ := ∑ t ∈ half p, quarter p (t*t)
  let offDiagonal (p : ℕ) : ℤ := ∑ a ∈ half p, ∑ b ∈ half p, if b<a then quarter p (a*b) else 0
  change bias p = 2*offDiagonal p+diagonal p
  let lo := fun a b : ℕ => if b<a then quarter p (a*b) else 0
  let eq := fun a b : ℕ => if a=b then quarter p (a*a) else 0
  have pair (a b : ℕ) : quarter p (a*b) = lo a b + lo b a + eq a b := by
    rcases lt_trichotomy a b with h|h|h
    · simp [lo,eq,h,not_lt.mpr h.le,h.ne,mul_comm]
    · subst b; simp [lo,eq]
    · simp [lo,eq,h,not_lt.mpr h.le,h.ne']
  unfold bias
  simp_rw [pair,Finset.sum_add_distrib]
  have tr : (∑ a ∈ half p, ∑ b ∈ half p, lo b a) = ∑ a ∈ half p, ∑ b ∈ half p, lo a b := Finset.sum_comm
  rw [tr]
  have diag : (∑ a ∈ half p, ∑ b ∈ half p, eq a b) = diagonal p := by
    unfold diagonal; apply sum_congr rfl; intro a ha; simp [eq,ha]
  rw [diag]; change offDiagonal p+offDiagonal p+diagonal p=_
  ring

end OMA.ThetaQuarter

open Finset
namespace OMA.ThetaQuarter


lemma cast_sign (p n : ℕ) (hn : (n:ZMod p) ≠ 0) :
    (fun {p : ℕ} (x : ZMod p) => (if x=0 then 0 else if 2*x.val<p then 1 else -1 : ℤ)) (n:ZMod p)=(fun (p x : ℕ) => (if 2*(x%p)<p then 1 else -1 : ℤ)) p n := by
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  let fieldSign {p : ℕ} (x : ZMod p) : ℤ := if x=0 then 0 else if 2*x.val<p then 1 else -1
  change fieldSign (n:ZMod p)=sign p n
  simp [fieldSign,hn,sign,ZMod.val_natCast]

theorem diagonal_formula (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (fun (p : ℕ) => (∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (t*t) : ℤ)) p = if p%8=7 then (fun (p : ℕ) [inst : Fact p.Prime] => (∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, quadraticChar (ZMod p) (t:ZMod p) : ℤ)) p else 0 := by
  let half (p : ℕ) := Icc 1 (p/2)
  let sign (p x : ℕ) : ℤ := if 2*(x%p)<p then 1 else -1
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let fieldSign {p : ℕ} (x : ZMod p) : ℤ := if x=0 then 0 else if 2*x.val<p then 1 else -1
  let diagonal (p : ℕ) : ℤ := ∑ t ∈ half p, quarter p (t*t)
  let excess (p : ℕ) [Fact p.Prime] : ℤ := ∑ t ∈ half p, quadraticChar (ZMod p) (t:ZMod p)
  change diagonal p = if p%8=7 then excess p else 0
  have pp : p.Prime := Fact.out
  have odd := pp.odd_of_ne_two (by omega)
  have two : (2:ZMod p)≠0 := by
    intro bad
    have v := ZMod.val_natCast_of_lt (n:=p) (a:=2) hp
    rw [Nat.cast_two,bad,ZMod.val_zero] at v; omega
  let f := fun x : ZMod p => fieldSign (x^2) + fieldSign (2*x^2)
  have sumF : (∑ x : ZMod p, f x) = 4*diagonal p := by
    rw [field_sum_half p hp f (by simp [f,fieldSign])]
    unfold diagonal; rw [Finset.mul_sum]; apply sum_congr rfl
    intro t ht
    have v := ZMod.val_natCast_of_lt (n:=p) (a:=t) (by simp only [half,mem_Icc] at ht; omega)
    have nz : (t:ZMod p)≠0 := by
      intro z; rw [z,ZMod.val_zero] at v; simp only [half,mem_Icc] at ht; omega
    have oneR : fieldSign ((t:ZMod p)^2)=sign p (t*t) := by
      rw [pow_two,←Nat.cast_mul]; apply cast_sign; push_cast; exact mul_ne_zero nz nz
    have twoR : fieldSign (2*(t:ZMod p)^2)=sign p (2*(t*t)) := by
      have h : ((2*(t*t):ℕ):ZMod p)=2*(t:ZMod p)^2 := by push_cast; ring
      rw [←h]; apply cast_sign; rw [h]; exact mul_ne_zero two (pow_ne_zero _ nz)
    dsimp only [f]; rw [neg_sq,oneR,twoR,double_sign p (t*t) odd]; ring
  obtain ⟨zero,weighted⟩ := fieldSign_weight p hp
  have s1 := scaled_squares p hp 1 one_ne_zero fieldSign zero
  simp only [one_mul,map_one] at s1
  have s2 := scaled_squares p hp 2 two fieldSign zero
  have eq : 4*diagonal p = (1+quadraticChar (ZMod p) 2)*(1-quadraticChar (ZMod p) (-1))*excess p := by
    rw [←sumF]; dsimp only [f]; rw [Finset.sum_add_distrib,s1,s2,weighted]
    unfold excess; ring
  have ch2 : quadraticChar (ZMod p) 2=ZMod.χ₈ p := by
    simpa only [ZMod.card] using (quadraticChar_two (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega))
  have chm : quadraticChar (ZMod p) (-1)=ZMod.χ₄ p := by
    simpa only [legendreSym,Int.cast_neg,Int.cast_one] using (legendreSym.at_neg_one (p:=p) (by omega))
  rw [ch2,chm,ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four] at eq
  obtain ⟨k,hk⟩ := odd
  have mods : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases mods with h|h|h|h
  all_goals simp [h,show p%2≠0 by omega,show p%4=(p%8)%4 by omega] at eq ⊢ <;> omega
end OMA.ThetaQuarter

open Finset
namespace OMA.ThetaQuarter

theorem upper_card (p : ℕ) (odd : Odd p) (gt : 2<p) : ((fun (p : ℕ) => (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)) p).card=p/4 := by
  let upper (p : ℕ) := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  change (upper p).card=p/4
  obtain ⟨k,hk⟩ := odd
  have card : (upper p).card=(Icc 1 (p/4)).card := by
    refine Finset.card_bij' (fun a _ => (p-a)/2) (fun j _ => p-2*j) ?_ ?_ ?_ ?_
    · intro a ha; simp only [upper,mem_filter,mem_Ico,Nat.odd_iff] at ha; simp only [mem_Icc]; omega
    · intro j hj; simp only [mem_Icc] at hj; simp only [upper,mem_filter,mem_Ico,Nat.odd_iff]; omega
    · intro a ha; simp only [upper,mem_filter,mem_Ico,Nat.odd_iff] at ha; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
  rw [card,Nat.card_Icc]; omega
end OMA.ThetaQuarter

namespace OMA.ThetaQuarter
open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2 (F_step coprime_mod)

theorem block_identity (p : ℕ) (prime : p.Prime) (hp : 2<p) :
    (fun (p : ℕ) => (∑ a ∈ (fun (p : ℕ) => (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)) p, ∑ j ∈ Ico 1 (p%a), (-1:ℤ)^(a*j/(p%a)) : ℤ)) p = -2*(fun (p : ℕ) => (∑ b ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, ∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (b*t) : ℤ)) p-((fun (p : ℕ) => (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)) p).card := by
  let half (p : ℕ) := Icc 1 (p/2)
  let upper (p : ℕ) := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let bias (p : ℕ) : ℤ := ∑ b ∈ half p, ∑ t ∈ half p, quarter p (b*t)
  let block (p : ℕ) : ℤ := ∑ a ∈ upper p, ∑ j ∈ Ico 1 (p%a), (-1:ℤ)^(a*j/(p%a))
  change block p = -2*bias p-(upper p).card
  have row (a : ℕ) (ha : a ∈ upper p) : (∑ j ∈ Ico 1 p, (-1:ℤ)^(a*j/p)) =
      1+∑ j ∈ Ico 1 (p%a), (-1:ℤ)^(a*j/(p%a)) := by
    simp only [upper,mem_filter,mem_Ico] at ha
    have qa : p/a=1 := by apply Nat.div_eq_of_lt_le <;> omega
    rw [F_step a p (by omega) (coprime_mod p a prime (by omega) ha.1.2).2,if_pos ha.2.1,qa]
    norm_num
  have sum := first_block_identity p prime hp
  rw [Finset.sum_congr rfl row,Finset.sum_add_distrib] at sum
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at sum
  unfold block; linarith

theorem exact_margin (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    5*(fun (p : ℕ) => (∑ a ∈ (fun (p : ℕ) => (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)) p, ∑ j ∈ Ico 1 (p%a), (-1:ℤ)^(a*j/(p%a)) : ℤ)) p + 2*(fun (p : ℕ) => (∑ a ∈ (Ico 1 p).filter Odd, ((p/a:ℕ):ℤ) : ℤ)) p = 2*(fun (p : ℕ) => (∑ a ∈ (Ico 1 p).filter Odd, ((p/a:ℕ):ℤ) : ℤ)) p - 5*((p/4:ℕ):ℤ) - 20*(fun (p : ℕ) => (∑ a ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, ∑ b ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, if b<a then (fun (p x : ℕ) => ((if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0) : ℤ)) p (a*b) else 0 : ℤ)) p -
        10*(if p%8=7 then (fun (p : ℕ) [inst : Fact p.Prime] => (∑ t ∈ (fun (p : ℕ) => Icc 1 (p/2)) p, quadraticChar (ZMod p) (t:ZMod p) : ℤ)) p else 0) := by
  let half (p : ℕ) := Icc 1 (p/2)
  let upper (p : ℕ) := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let offDiagonal (p : ℕ) : ℤ := ∑ a ∈ half p, ∑ b ∈ half p, if b<a then quarter p (a*b) else 0
  let excess (p : ℕ) [Fact p.Prime] : ℤ := ∑ t ∈ half p, quadraticChar (ZMod p) (t:ZMod p)
  let mainTerm (p : ℕ) : ℤ := ∑ a ∈ (Ico 1 p).filter Odd, ((p/a:ℕ):ℤ)
  let block (p : ℕ) : ℤ := ∑ a ∈ upper p, ∑ j ∈ Ico 1 (p%a), (-1:ℤ)^(a*j/(p%a))
  change 5*block p + 2*mainTerm p = 2*mainTerm p - 5*((p/4:ℕ):ℤ) - 20*offDiagonal p - 10*(if p%8=7 then excess p else 0)
  let bias (p : ℕ) : ℤ := ∑ b ∈ half p, ∑ t ∈ half p, quarter p (b*t)
  let diagonal (p : ℕ) : ℤ := ∑ t ∈ half p, quarter p (t*t)
  have hb := block_identity p Fact.out hp
  have hs := split_diagonal p
  have hd := diagonal_formula p hp
  have hc := upper_card p ((Fact.out : p.Prime).odd_of_ne_two (by omega)) hp
  change block p = -2*bias p-(upper p).card at hb
  change bias p = 2*offDiagonal p+diagonal p at hs
  change diagonal p = (if p%8=7 then excess p else 0) at hd
  change (upper p).card = p/4 at hc
  rw [hb,hs,hd,hc]; ring
end OMA.ThetaQuarter

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R2
open OMA.ThetaQuarter

/-- Outside the exceptional residue class every square contributes zero in total,
so only unordered products of different positive integers need to be estimated. -/
def H1 : Prop :=
  let half (p : ℕ) := Icc 1 (p/2)
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let offDiagonal (p : ℕ) : ℤ := ∑ a ∈ half p, ∑ b ∈ half p, if b<a then quarter p (a*b) else 0
  let mainTerm (p : ℕ) : ℤ := ∑ a ∈ (Ico 1 p).filter Odd, ((p/a:ℕ):ℤ)
  ∀ p : ℕ, p.Prime → 2<p → p%8≠7 →
    20*offDiagonal p+5*((p/4:ℕ):ℤ) ≤ 2*mainTerm p

/-- For p congruent to 7 modulo 8 the diagonal is precisely the classical
quadratic excess on the lower half of the reduced residues. -/
def H2 : Prop :=
  let half (p : ℕ) := Icc 1 (p/2)
  let quarter (p x : ℕ) : ℤ := (if 4*(x%p)<p then 1 else 0) - (if 3*p<4*(x%p) then 1 else 0)
  let offDiagonal (p : ℕ) : ℤ := ∑ a ∈ half p, ∑ b ∈ half p, if b<a then quarter p (a*b) else 0
  let excess (p : ℕ) [Fact p.Prime] : ℤ := ∑ t ∈ half p, quadraticChar (ZMod p) (t:ZMod p)
  let mainTerm (p : ℕ) : ℤ := ∑ a ∈ (Ico 1 p).filter Odd, ((p/a:ℕ):ℤ)
  ∀ (p : ℕ) (pp : p.Prime), 2<p → p%8=7 →
    20*offDiagonal p+5*((p/4:ℕ):ℤ)+10*(@excess p ⟨pp⟩) ≤ 2*mainTerm p

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2.H1 := by
  let upper (p : ℕ) := (Ico 3 p).filter (fun a => Odd a ∧ p < 2*a)
  let mainTerm (p : ℕ) : ℤ := ∑ a ∈ (Ico 1 p).filter Odd, ((p/a:ℕ):ℤ)
  let block (p : ℕ) : ℤ := ∑ a ∈ upper p, ∑ j ∈ Ico 1 (p%a), (-1:ℤ)^(a*j/(p%a))
  change H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2.H1
  intro away exceptional p prime hp
  letI : Fact p.Prime := ⟨prime⟩
  change 0 ≤ 5*block p+2*mainTerm p
  rw [exact_margin p hp]
  by_cases h : p%8=7
  · rw [if_pos h]; linarith [exceptional p prime hp h]
  · rw [if_neg h]; linarith [away p prime hp h]
end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R2

