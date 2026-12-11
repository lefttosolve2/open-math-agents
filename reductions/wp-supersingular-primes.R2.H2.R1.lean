import OMAReductions.R_wp_supersingular_primes_R2

/-!
The vanishing of the cubic Legendre sum is invariant under
quadratic twisting away from the primes dividing the twisting parameter.
-/

namespace OMA.R_wp_supersingular_primes_R2_H2_R1

open Filter OMA.S_wp_supersingular_primes
open scoped Topology BigOperators

private theorem sum_character_eq (p : ℕ) [Fact p.Prime] (A B : ℤ) :
    (∑ x ∈ Finset.range p, legendreSym p ((x : ℤ)^3 + A*(x : ℤ) + B)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (x^3+(A:ZMod p)*x+(B:ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro i
  have hval : (ZMod.finEquiv p i).val = i.val := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p => rfl
  have hcast : (i.val : ZMod p) = ZMod.finEquiv p i := by
    simpa only [hval] using ZMod.natCast_zmod_val (ZMod.finEquiv p i)
  simp only [legendreSym,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [hcast]
  rfl

/-- Twisting changes the cubic Legendre sum by a nonzero character factor. -/
theorem twist_sum (p : ℕ) [Fact p.Prime] (A B d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    (∑ x ∈ Finset.range p, legendreSym p
      ((x : ℤ)^3 + (d^2*A)*(x : ℤ) + d^3*B)) =
      quadraticChar (ZMod p) ((d : ZMod p)^3) *
        ∑ x ∈ Finset.range p, legendreSym p ((x : ℤ)^3 + A*(x : ℤ) + B) := by
  simp only [sum_character_eq,Int.cast_mul,Int.cast_pow]
  let e := Equiv.mulLeft₀ (d:ZMod p) hd
  let f (x : ZMod p) :=
    quadraticChar (ZMod p) (x^3+((d:ZMod p)^2*(A:ZMod p))*x+(d:ZMod p)^3*(B:ZMod p))
  change (∑ x : ZMod p, f x) =
    quadraticChar (ZMod p) ((d:ZMod p)^3) * ∑ x : ZMod p,
      quadraticChar (ZMod p) (x^3+(A:ZMod p)*x+(B:ZMod p))
  calc
    _ = ∑ x : ZMod p, f (e x) := (Equiv.sum_comp e f).symm
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) ((d:ZMod p)^3) *
        quadraticChar (ZMod p) (x^3+(A:ZMod p)*x+(B:ZMod p)) := by
      apply Finset.sum_congr rfl
      intro x _
      have hx : e x = (d:ZMod p)*x := rfl
      have hpoly : (e x)^3 + ((d:ZMod p)^2*(A:ZMod p))*e x + (d:ZMod p)^3*(B:ZMod p) =
          (d:ZMod p)^3*(x^3+(A:ZMod p)*x+(B:ZMod p)) := by rw [hx]; ring
      dsimp only [f]
      rw [hpoly,map_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem disc_twist (A B d : ℤ) :
    4*(d^2*A)^3+27*(d^3*B)^2 = d^6*(4*A^3+27*B^2) := by ring

theorem jInv_twist (A B d : ℤ) (hd : d ≠ 0) :
    jInv (d^2*A) (d^3*B) = jInv A B := by
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h6 : (d : ℚ)^6 ≠ 0 := pow_ne_zero _ hq
  unfold jInv
  push_cast
  rw [show 1728*(4*((d:ℚ)^2*(A:ℚ))^3) =
      (d:ℚ)^6*(1728*(4*(A:ℚ)^3)) by ring,
    show 4*((d:ℚ)^2*(A:ℚ))^3+27*((d:ℚ)^3*(B:ℚ))^2 =
      (d:ℚ)^6*(4*(A:ℚ)^3+27*(B:ℚ)^2) by ring]
  exact mul_div_mul_left _ _ h6


private theorem nonzero_coefficients {A B : ℤ} (disc : 4*A^3+27*B^2 ≠ 0) (cm : jInv A B ∉ cmJ) :
    A ≠ 0 ∧ B ≠ 0 := by
  constructor
  · intro h
    subst A
    exact cm (by simp [jInv,cmJ])
  · intro h
    subst B
    have hA : A ≠ 0 := by intro h; subst A; norm_num at disc
    have hAq : (A : ℚ) ≠ 0 := by exact_mod_cast hA
    have hfour : (4 : ℚ)*(A:ℚ)^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hAq)
    have hj : jInv A 0 = 1728 := by
      unfold jInv
      simp only [Int.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,add_zero]
      field_simp
    exact cm (by rw [hj]; simp [cmJ])

/-- Cancel the common factor in the ratio 4A³/(27B²). The two
short Weierstrass models have identical integer twists. -/
theorem canonical_twists {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ a b g d : ℤ, 0 < b ∧ Int.gcd a b = 1 ∧ g ≠ 0 ∧ d ≠ 0 ∧
      d^2*A = g^2*(3*a*b) ∧ d^3*B = g^3*(2*a*b^2) := by
  let u : ℤ := 4*A^3
  let v : ℤ := 27*B^2
  let g : ℕ := Int.gcd u v
  let a : ℤ := u/(g:ℤ)
  let b : ℤ := v/(g:ℤ)
  let d : ℤ := 18*A*B
  have hv : 0 < v := by dsimp [v]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hB)
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => hv.ne' (Int.gcd_eq_zero_iff.mp h).2
  have hg' : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hA) hB
  have ha : (g:ℤ)*a=u := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hb : (g:ℤ)*b=v := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hbpos : 0 < b := by
    by_contra! h
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg g) h
    exact hv.not_ge (hb ▸ nonpos)
  have hgcd : g*Int.gcd a b = g*1 := by
    calc
      g*Int.gcd a b = Int.gcd ((g:ℤ)*a) ((g:ℤ)*b) := by
        simpa using (Int.gcd_mul_left (g:ℤ) a b).symm
      _ = g*1 := by rw [ha,hb,mul_one]
  have reduced : Int.gcd a b = 1 := Nat.eq_of_mul_eq_mul_left hg hgcd
  refine ⟨a,b,g,d,hbpos,reduced,hg',hd,?_,?_⟩
  · calc
      d^2*A = 3*u*v := by dsimp [d,u,v]; ring
      _ = (g:ℤ)^2*(3*a*b) := by rw [←ha,←hb]; ring
  · calc
      d^3*B = 2*u*v^2 := by dsimp [d,u,v]; ring
      _ = (g:ℤ)^3*(2*a*b^2) := by rw [←ha,←hb]; ring

private theorem twist_good_prime (A B d : ℤ) (p : ℕ) (hd : ¬ (p:ℤ) ∣ d) :
    (∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p:ℤ) ∣ 4*A^3+27*B^2 ∧
      ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x:ℤ)^3+A*(x:ℤ)+B) = 0) ↔
    (∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p:ℤ) ∣ 4*(d^2*A)^3+27*(d^3*B)^2 ∧
      ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x:ℤ)^3+(d^2*A)*(x:ℤ)+d^3*B) = 0) := by
  apply exists_congr
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have hz : (d:ZMod p) ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  have disc :
      (¬ (p:ℤ) ∣ 4*A^3+27*B^2) ↔ (¬ (p:ℤ) ∣ 4*(d^2*A)^3+27*(d^3*B)^2) := by
    rw [disc_twist,← ZMod.intCast_zmod_eq_zero_iff_dvd (4*A^3+27*B^2) p,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd (d^6*(4*A^3+27*B^2)) p]
    push_cast
    simp [hz]
  apply and_congr_right
  intro _
  refine and_congr disc ?_
  have hsum := twist_sum p A B d hz
  have hchar : quadraticChar (ZMod p) ((d:ZMod p)^3) ≠ 0 := by
    rw [ne_eq,quadraticChar_eq_zero_iff]
    exact pow_ne_zero _ hz
  rw [hsum,mul_eq_zero]
  simp only [hchar,false_or]

private theorem bounded_finite (P : ℕ → Prop) (X : ℝ) :
    Finite {p : ℕ // (p:ℝ) ≤ X ∧ P p} := by
  let f (p : {p : ℕ // (p:ℝ) ≤ X ∧ P p}) : Fin (⌈X⌉₊ + 1) :=
    ⟨p.val, Nat.lt_succ_of_le (by exact_mod_cast p.property.1.trans (Nat.le_ceil X))⟩
  exact Finite.of_injective f fun a b h => Subtype.ext (congrArg Fin.val h)

private theorem count_le_add (P Q : ℕ → Prop) (X : ℝ) (N : ℕ)
    (agree : ∀ p, N < p → (P p ↔ Q p)) :
    Nat.card {p : ℕ // (p:ℝ) ≤ X ∧ P p} ≤
      Nat.card {p : ℕ // (p:ℝ) ≤ X ∧ Q p} + (N+1) := by
  classical
  let A := {p : ℕ // (p:ℝ) ≤ X ∧ P p}
  let B := {p : ℕ // (p:ℝ) ≤ X ∧ Q p}
  let f (x : A) : B ⊕ Fin (N+1) :=
    if h : x.val ≤ N then .inr ⟨x.val,Nat.lt_succ_of_le h⟩
    else .inl ⟨x.val,x.property.1,(agree x.val (lt_of_not_ge h)).mp x.property.2⟩
  let val : B ⊕ Fin (N+1) → ℕ := Sum.elim Subtype.val Fin.val
  have hvalue (x : A) : val (f x) = x.val := by dsimp [f]; split <;> rfl
  have inj : Function.Injective f := fun a b h => Subtype.ext (by
    simpa only [hvalue] using congrArg val h)
  have : Finite B := bounded_finite Q X
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum,Nat.card_fin] at h
  exact h

private theorem not_dvd_above_natAbs {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : d.natAbs < p) :
    ¬ (p:ℤ) ∣ d := by
  intro div
  have h : p ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr div
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h)

private theorem eventual_scale_ge {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, K ≤ c*Real.sqrt X/Real.log X := by
  have hlim : Tendsto (fun X : ℝ => Real.log X / Real.sqrt X) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have small := hlim.eventually (Iio_mem_nhds (div_pos hc hK))
  filter_upwards [small,eventually_gt_atTop (2:ℝ)] with X hsmall hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hle : Real.log X/Real.sqrt X < c/K := hsmall
  have h := (div_lt_iff₀ hsqrt).mp hle
  apply (le_div_iff₀ hlog).mpr
  calc
    K*Real.log X ≤ K*(c/K*Real.sqrt X) := mul_le_mul_of_nonneg_left h.le hK.le
    _ = c*Real.sqrt X := by field_simp

/-- Lower estimate for the model attached to the reduced ratio a/b. -/
def H1 : Prop :=
  ∀ a b : ℤ, 0 < b → Int.gcd a b = 1 →
    4*(3*a*b)^3+27*(2*a*b^2)^2 ≠ 0 → jInv (3*a*b) (2*a*b^2) ∉ cmJ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      let cnt : ℕ := Nat.card {p : ℕ // (p:ℝ) ≤ X ∧
        ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p:ℤ) ∣ 4*(3*a*b)^3+27*(2*a*b^2)^2 ∧
          ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩
            ((x:ℤ)^3+(3*a*b)*(x:ℤ)+2*a*b^2) = 0}
      c*Real.sqrt X/Real.log X ≤ cnt

/-- Upper estimate for the same coprime parameter family. -/
def H2 : Prop :=
  ∀ a b : ℤ, 0 < b → Int.gcd a b = 1 →
    4*(3*a*b)^3+27*(2*a*b^2)^2 ≠ 0 → jInv (3*a*b) (2*a*b^2) ∉ cmJ →
    ∃ c : ℝ, ∀ᶠ X in atTop,
      let cnt : ℕ := Nat.card {p : ℕ // (p:ℝ) ≤ X ∧
        ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p:ℤ) ∣ 4*(3*a*b)^3+27*(2*a*b^2)^2 ∧
          ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩
            ((x:ℤ)^3+(3*a*b)*(x:ℤ)+2*a*b^2) = 0}
      (cnt:ℝ) ≤ c*Real.sqrt X/Real.log X

theorem main : H1 → H2 → OMA.R_wp_supersingular_primes_R2.H2 := by
  intro lower upper A B disc cm
  obtain ⟨ha,hb⟩ := nonzero_coefficients disc cm
  obtain ⟨a,b,g,d,hbpos,hcop,hg,hd,hA,hB⟩ := canonical_twists ha hb
  have discEq : d^6*(4*A^3+27*B^2) = g^6*(4*(3*a*b)^3+27*(2*a*b^2)^2) := by
    rw [←disc_twist A B d, hA,hB, disc_twist]
  have canonicalDisc : 4*(3*a*b)^3+27*(2*a*b^2)^2 ≠ 0 := by
    intro h
    rw [h,mul_zero] at discEq
    exact (mul_ne_zero (pow_ne_zero _ hd) disc) discEq
  have canonicalJ : jInv (3*a*b) (2*a*b^2) = jInv A B := by
    calc
      _ = jInv (g^2*(3*a*b)) (g^3*(2*a*b^2)) := (jInv_twist _ _ _ hg).symm
      _ = jInv (d^2*A) (d^3*B) := by rw [hA,hB]
      _ = _ := jInv_twist _ _ _ hd
  have canonicalCM : jInv (3*a*b) (2*a*b^2) ∉ cmJ := by rwa [canonicalJ]
  let P (p : ℕ) : Prop :=
    ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p:ℤ) ∣ 4*A^3+27*B^2 ∧
      ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x:ℤ)^3+A*(x:ℤ)+B) = 0
  let Q (p : ℕ) : Prop :=
    ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p:ℤ) ∣ 4*(3*a*b)^3+27*(2*a*b^2)^2 ∧
      ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩
        ((x:ℤ)^3+(3*a*b)*(x:ℤ)+2*a*b^2) = 0
  let N := max d.natAbs g.natAbs
  have agree (p : ℕ) (hp : N < p) : P p ↔ Q p := by
    have h1 := twist_good_prime A B d p (not_dvd_above_natAbs hd ((le_max_left _ _).trans_lt hp))
    have h2 := twist_good_prime (3*a*b) (2*a*b^2) g p
      (not_dvd_above_natAbs hg ((le_max_right _ _).trans_lt hp))
    rw [←hA,←hB] at h2
    exact h1.trans h2.symm
  obtain ⟨l,hl,hlev⟩ := lower a b hbpos hcop canonicalDisc canonicalCM
  obtain ⟨u,huev⟩ := upper a b hbpos hcop canonicalDisc canonicalCM
  let K : ℝ := ((N+1:ℕ):ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨l/2,u+1,by positivity,?_⟩
  filter_upwards [hlev,huev,eventual_scale_ge hK (show 0 < l/2 by positivity),
    eventual_scale_ge hK (show (0:ℝ) < 1 by norm_num)] with X hlow hupp hsmall hlarge
  let cnt := Nat.card {p : ℕ // (p:ℝ) ≤ X ∧ P p}
  let other := Nat.card {p : ℕ // (p:ℝ) ≤ X ∧ Q p}
  have h1 : cnt ≤ other + (N+1) := count_le_add P Q X N agree
  have h2 : other ≤ cnt + (N+1) := count_le_add Q P X N (fun p hp => (agree p hp).symm)
  have first : (cnt:ℝ) ≤ (other:ℝ)+K := by dsimp only [K]; exact_mod_cast h1
  have second : (other:ℝ) ≤ (cnt:ℝ)+K := by dsimp only [K]; exact_mod_cast h2
  change l*Real.sqrt X/Real.log X ≤ (other:ℝ) at hlow
  change (other:ℝ) ≤ u*Real.sqrt X/Real.log X at hupp
  change l/2*Real.sqrt X/Real.log X ≤ (cnt:ℝ) ∧
    (cnt:ℝ) ≤ (u+1)*Real.sqrt X/Real.log X
  simp only [mul_div_assoc] at hlow hupp hsmall hlarge ⊢
  exact ⟨by linarith only [hlow,hsmall,second], by linarith only [hupp,hlarge,first]⟩

end OMA.R_wp_supersingular_primes_R2_H2_R1
