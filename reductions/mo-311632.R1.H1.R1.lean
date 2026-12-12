import OMAReductions.R_mo_311632_R1

/-!
# Endpoint dominance for the resultant bound

Write T for the sum of the absolute interior coefficients. When both
endpoint coefficients dominate T and are nonzero, the sharp scale
(D/2)^D is attained as a lower bound even before any loss in L.
In particular this settles all trinomials with coefficients ±1.
A zero constant term is removed using the exact identity
|Res(XQ,(XQ)')| = |Q(0)|² |Res(Q,Q')| for Q of positive degree.
Monomial substitutions preserve the bound with exactly the same exponent.
It remains to treat exponents with no nontrivial common divisor
with both endpoints nonzero and at least one strictly smaller than T.
-/

namespace OMA.R_mo_311632_R1_H1_R1

open Polynomial Finset

def H1 : Prop :=
  ∃ B : ℕ, ∀ P : ℤ[X], let D := P.natDegree
    let L := ∑ i ∈ P.support, |P.coeff i|
    let T := ∑ i ∈ (P.support.erase D).erase 0, |P.coeff i|
    let R := resultant P P.derivative D (D-1)
    R ≠ 0 → |P.derivative.content| * L < (D:ℤ) →
      P.coeff 0 ≠ 0 → min |P.leadingCoeff| |P.coeff 0| < T →
      (∀ k : ℕ, 2 ≤ k → ∃ i ∈ P.support, ¬ k ∣ i) →
      (D:ℤ)^D ≤ (L^B)^D * |R|

/-- The complex estimate needs neither integrality nor distinct roots. -/
def H2 : Prop :=
  ∀ p : ℂ[X], let D := p.natDegree
    let T := ∑ i ∈ (p.support.erase D).erase 0, ‖p.coeff i‖
    0 < D → p.coeff 0 ≠ 0 → T ≤ min ‖p.leadingCoeff‖ ‖p.coeff 0‖ →
    (D:ℝ)^D * ‖p.leadingCoeff‖^D * ‖p.coeff 0‖^(D-1) ≤
      2^D * ‖resultant p p.derivative D (D-1)‖

/-- Exact effect of replacing X by X^k on the derivative resultant. -/
def H3 : Prop :=
  ∀ Q : ℤ[X], ∀ k : ℕ, 0 < Q.natDegree → 0 < k →
    let P := expand ℤ k Q
    |resultant P P.derivative P.natDegree (P.natDegree-1)| =
      (k:ℤ)^P.natDegree * |Q.coeff 0|^(k-1) *
        |resultant Q Q.derivative Q.natDegree (Q.natDegree-1)|^k

section Bound

private theorem from_complex (h : H2) (P : ℤ[X]) (hd : 0 < P.natDegree) (hc : P.coeff 0 ≠ 0)
    (ht : (∑ i ∈ (P.support.erase P.natDegree).erase 0, |P.coeff i|) ≤
      min |P.leadingCoeff| |P.coeff 0|) :
    (P.natDegree:ℤ)^P.natDegree ≤
      2^P.natDegree * |resultant P P.derivative P.natDegree (P.natDegree-1)| := by
  let φ := Int.castRingHom ℂ
  have inj : Function.Injective φ := Int.cast_injective
  have deg := natDegree_map_eq_of_injective inj P
  have hl : ‖(P.map φ).leadingCoeff‖ = |(P.leadingCoeff:ℝ)| := by
    rw [leadingCoeff_map_of_injective inj]
    exact Complex.norm_intCast _
  have hv (i : ℕ) : ‖(P.map φ).coeff i‖ = |(P.coeff i:ℝ)| := by
    rw [coeff_map]
    exact Complex.norm_intCast _
  have hct : (P.map φ).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff φ inj).mpr hc
  have hx : (∑ i ∈ ((P.map φ).support.erase (P.map φ).natDegree).erase 0, ‖(P.map φ).coeff i‖) ≤
      min ‖(P.map φ).leadingCoeff‖ ‖(P.map φ).coeff 0‖ := by
    rw [deg, support_map_of_injective _ inj, hl]
    simp_rw [hv]
    exact_mod_cast ht
  have he := h (P.map φ) (deg.symm ▸ hd) hct hx
  rw [deg,hl,hv,derivative_map,resultant_map_map] at he
  have he' : (P.natDegree:ℤ)^P.natDegree * |P.leadingCoeff|^P.natDegree *
      |P.coeff 0|^(P.natDegree-1) ≤
      2^P.natDegree * |resultant P P.derivative P.natDegree (P.natDegree-1)| := by
    change _ ≤ _ * ‖((resultant P P.derivative P.natDegree (P.natDegree-1):ℤ):ℂ)‖ at he
    rw [Complex.norm_intCast] at he
    exact_mod_cast he
  have hp : P ≠ 0 := by intro h';simp [h'] at hc
  have hl' := Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl' : 1 ≤ |P.leadingCoeff|^P.natDegree)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Int.one_le_abs hc))).trans he')

private noncomputable def mass (P : ℤ[X]) := ∑ i ∈ P.support, |P.coeff i|

private noncomputable def R (P : ℤ[X]) := resultant P P.derivative P.natDegree (P.natDegree-1)

private theorem mass_X (Q : ℤ[X]) : mass Q = mass (X*Q) := by
  unfold mass
  refine sum_bij (fun i _ => i+1) (fun i hi => ?_)
    (fun i _ j _ e => Nat.succ.inj e) (fun j hj => ?_) (fun i _ => ?_)
  · rwa [mem_support_iff, coeff_X_mul, ← mem_support_iff]
  · cases j with
    | zero => simp at hj
    | succ j => exact ⟨j, by simpa [mem_support_iff, coeff_X_mul] using hj, rfl⟩
  · rw [coeff_X_mul]

private theorem R_X (Q : ℤ[X]) (hd : 0 < Q.natDegree) :
    |R (X*Q)| = |Q.coeff 0|^2 * |R Q| := by
  have hq : Q ≠ 0 := by intro h; simp [h] at hd
  have hx := natDegree_X_mul hq
  have ht : (derivative (X*Q)).natDegree ≤ Q.natDegree := by
    rw [natDegree_derivative,hx,Nat.add_sub_cancel]
  have hmul := resultant_mul_left X Q _ _ ht
  rw [natDegree_X, add_comm 1] at hmul
  have hleft := resultant_X_pow_left (derivative (X*Q)) 1 _ ht
  rw [pow_one,pow_one,derivative_mul,derivative_X,one_mul,coeff_add,coeff_X_mul_zero,
    add_zero] at hleft
  have hright : resultant Q (derivative (X*Q)) Q.natDegree Q.natDegree =
      (-1)^Q.natDegree * Q.coeff 0 * R Q := by
    have h := resultant_mul_right Q X Q.derivative _ le_rfl
    rw [natDegree_X,natDegree_derivative,add_comm 1, Nat.sub_add_cancel hd] at h
    have ha := resultant_X_pow_right Q _ 1 le_rfl
    rw [pow_one,mul_one,pow_one] at ha
    have he := resultant_add_mul_right Q (X*Q.derivative) 1 Q.natDegree Q.natDegree
      (by simp) le_rfl
    rw [mul_one] at he
    rw [derivative_mul,derivative_X,one_mul,add_comm,he,h,ha,R]
  have he : resultant X (derivative (X*Q)) 1 Q.natDegree = Q.coeff 0 := by
    rw [derivative_mul,derivative_X,one_mul]
    exact hleft
  rw [R,hx,Nat.add_sub_cancel,hmul,he,hright]
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sq,mul_assoc]

private theorem mass_two (Q : ℤ[X]) (hd : 0 < Q.natDegree) (hc : Q.coeff 0 ≠ 0) :
    2 ≤ mass Q := by
  have hp : Q ≠ 0 := by intro he; simp [he] at hc
  have hx : 0 ∈ Q.support.erase Q.natDegree := mem_erase.mpr ⟨hd.ne,mem_support_iff.mpr hc⟩
  rw [mass,← add_sum_erase _ _ (natDegree_mem_support_of_nonzero hp),← add_sum_erase _ _ hx]
  have ht : 0 ≤ ∑ i ∈ (Q.support.erase Q.natDegree).erase 0, |Q.coeff i| :=
    sum_nonneg fun i _ => abs_nonneg _
  have ha : 1 ≤ |Q.coeff Q.natDegree| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  linarith [Int.one_le_abs hc]

private theorem promote {n : ℕ} (hn : 0 < n) {L r : ℤ} (hL : 2 ≤ L) (hr : 0 ≤ r)
    {B : ℕ} (h : (n:ℤ)^n ≤ (L^B)^n*r) :
    ((n:ℤ)+1)^(n+1) ≤ (L^(B+2))^(n+1)*r := by
  have h2 : 1 ≤ L := by omega
  have ht : (n:ℤ)+1 ≤ L^n := by
    have hh : (n:ℤ)+1 ≤ 2^n := by exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    exact hh.trans (pow_le_pow_left₀ (by norm_num) hL _)
  have he : (n:ℤ)+1 ≤ L*n := by nlinarith
  rw [pow_succ' ((n:ℤ)+1)]
  calc
    _ ≤ L^n*(L*n)^n := mul_le_mul ht (pow_le_pow_left₀ (by positivity) he _) (by positivity)
      (pow_nonneg (by omega) _)
    _ = (L^2)^n * (n:ℤ)^n := by rw [sq,mul_pow,mul_pow,mul_assoc]
    _ ≤ (L^2)^n*((L^B)^n*r) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (L^(B+2))^n*r := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ h2) (Nat.le_succ _)) hr

private theorem mass_expand {k : ℕ} (hk : 0 < k) (Q : ℤ[X]) :
    mass (expand ℤ k Q) = mass Q := by
  unfold mass
  symm
  refine sum_bij (fun i _ => i*k) (fun i hi => ?_)
    (fun i _ j _ e => (Nat.mul_right_cancel_iff hk).mp e) (fun j hj => ?_) (fun i _ => ?_)
  · rwa [mem_support_iff, coeff_expand_mul hk, ← mem_support_iff]
  · rw [mem_support_iff,coeff_expand hk] at hj
    split at hj
    · rename_i h
      exact ⟨j/k,mem_support_iff.mpr hj,Nat.div_mul_cancel h⟩
    · exact (hj rfl).elim
  · rw [coeff_expand_mul hk]

private theorem expand_bound (e : H3) (N : ℕ) {Q : ℤ[X]} (hd : 0 < Q.natDegree)
    (hc : Q.coeff 0 ≠ 0) {k : ℕ} (hk : 0 < k)
    (h : (Q.natDegree:ℤ)^Q.natDegree ≤ (mass Q^N)^Q.natDegree * |R Q|) :
    let P := expand ℤ k Q
    (P.natDegree:ℤ)^P.natDegree ≤ (mass P^N)^P.natDegree * |R P| := by
  dsimp only
  have he : |R (expand ℤ k Q)| =
      (k:ℤ)^(expand ℤ k Q).natDegree * |Q.coeff 0|^(k-1) * |R Q|^k := e Q k hd hk
  rw [he,natDegree_expand,mass_expand hk,Nat.cast_mul,mul_pow]
  have hi := pow_le_pow_left₀ (by positivity) h k
  rw [mul_pow,← pow_mul,← pow_mul] at hi
  have hx : 0 ≤ mass Q := sum_nonneg fun i _ => abs_nonneg _
  calc
    _ ≤ ((mass Q^N)^(Q.natDegree*k) * |R Q|^k) * (k:ℤ)^(Q.natDegree*k) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ _ := (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (Int.one_le_abs hc) : 1 ≤ |Q.coeff 0|^(k-1))).trans_eq (by ring)

/-- Strip any common factor in the exponents. The exponent N is unchanged. -/
private theorem primitive (e : H3) (N : ℕ)
    (base : ∀ P : ℤ[X], 0 < P.natDegree → P.coeff 0 ≠ 0 → R P ≠ 0 →
      (∀ k : ℕ, 2 ≤ k → ∃ i ∈ P.support, ¬ k ∣ i) →
      (P.natDegree:ℤ)^P.natDegree ≤ (mass P^N)^P.natDegree * |R P|) :
    ∀ P : ℤ[X], 0 < P.natDegree → P.coeff 0 ≠ 0 → R P ≠ 0 →
      (P.natDegree:ℤ)^P.natDegree ≤ (mass P^N)^P.natDegree * |R P| := by
  suffices aux : ∀ d : ℕ, ∀ P : ℤ[X], P.natDegree = d → 0 < P.natDegree →
      P.coeff 0 ≠ 0 → R P ≠ 0 →
      (P.natDegree:ℤ)^P.natDegree ≤ (mass P^N)^P.natDegree * |R P| from
    fun P => aux _ P rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P he hd hc hr
    by_cases hp : ∀ k : ℕ, 2 ≤ k → ∃ i ∈ P.support, ¬ k ∣ i
    · exact base P hd hc hr hp
    push Not at hp
    obtain ⟨k,hk,div⟩ := hp
    have hk' : 0 < k := by omega
    let Q := contract k P
    have eq : P = expand ℤ k Q := by
      ext i
      rw [coeff_expand hk']
      split
      · rename_i h
        rw [show Q = contract k P from rfl,coeff_contract hk'.ne',Nat.div_mul_cancel h]
      · rename_i h
        exact not_not.mp (fun hi => h (div i (mem_support_iff.mpr hi)))
    have hq : Q.natDegree * k = d := by rw [← natDegree_expand, ← eq,he]
    have hqd : 0 < Q.natDegree := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hq;omega)
    have hlt : Q.natDegree < d := hq ▸ lt_mul_of_one_lt_right hqd hk
    have hqc : Q.coeff 0 ≠ 0 := by
      rw [show Q = contract k P from rfl,coeff_contract hk'.ne',zero_mul]
      exact hc
    have hqr : R Q ≠ 0 := by
      intro h
      have hz : |R (expand ℤ k Q)| =
          (k:ℤ)^(expand ℤ k Q).natDegree * |Q.coeff 0|^(k-1) * |R Q|^k := e Q k hqd hk'
      rw [← eq,h,abs_zero,zero_pow hk'.ne',mul_zero] at hz
      exact hr (abs_eq_zero.mp hz)
    rw [eq]
    exact expand_bound e N hqd hqc hk' (ih Q.natDegree hlt Q rfl hqd hqc hqr)

private theorem content (P : ℤ[X]) (hr : R P ≠ 0) :
    |P.derivative.content| ^ P.natDegree ≤ |R P| := by
  have eq : R P =
      P.derivative.content ^ P.natDegree *
        resultant P P.derivative.primPart P.natDegree (P.natDegree - 1) := by
    rw [R, ← resultant_C_mul_right, ← P.derivative.eq_C_content_mul_primPart]
  rw [eq] at hr ⊢
  rw [abs_mul, abs_pow]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _)
    (Int.one_le_abs (right_ne_zero_of_mul hr))

end Bound

theorem main : H1 → H2 → H3 → OMA.R_mo_311632_R1.H1 := by
  rintro ⟨B,h⟩ h2 h3
  have basic (P : ℤ[X]) (hd : 0 < P.natDegree) (hc : P.coeff 0 ≠ 0) (hr : R P ≠ 0)
      (hp : ∀ k : ℕ, 2 ≤ k → ∃ i ∈ P.support, ¬ k ∣ i) :
      (P.natDegree:ℤ)^P.natDegree ≤ (mass P^(B+1))^P.natDegree * |R P| := by
    have hL := mass_two P hd hc
    have hL' : 1 ≤ mass P := by omega
    have hl := le_self_pow₀ hL' (Nat.succ_ne_zero B)
    by_cases hs : |P.derivative.content| * mass P < (P.natDegree:ℤ)
    · by_cases ht : min |P.leadingCoeff| |P.coeff 0| <
          ∑ i ∈ (P.support.erase P.natDegree).erase 0, |P.coeff i|
      · exact (h P hr hs hc ht hp).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (pow_nonneg (by omega : 0 ≤ mass P) _)
            (pow_le_pow_right₀ hL' (Nat.le_succ B)) _) (abs_nonneg _))
      · exact (from_complex h2 P hd hc (le_of_not_gt ht)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (hL.trans hl) _) (abs_nonneg _))
    · have hi := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℤ) _) (le_of_not_gt hs) P.natDegree
      rw [mul_comm,mul_pow] at hi
      exact hi.trans (mul_le_mul (pow_le_pow_left₀ (by omega) hl _) (content P hr)
        (by positivity) (by positivity))
  have base := primitive h3 (B+1) basic
  refine ⟨B+1+2, ?_⟩
  intro P D L r hr hs
  have hL : 0 ≤ L := sum_nonneg fun i _ => abs_nonneg _
  have hdZ : (0:ℤ) < D := (mul_nonneg (abs_nonneg _) hL).trans_lt hs
  have hd : 0 < P.natDegree := by change 0 < D;exact_mod_cast hdZ
  change R P ≠ 0 at hr
  change (P.natDegree:ℤ)^P.natDegree ≤ (mass P^(B+1+2))^P.natDegree * |R P|
  by_cases hc : P.coeff 0 = 0
  · by_cases h1 : P.natDegree = 1
    · have hP : P ≠ 0 := by intro e; simp [e] at hd
      have hm : 1 ≤ mass P := by
        rw [mass,← add_sum_erase _ _ (natDegree_mem_support_of_nonzero hP)]
        exact (Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)).trans
          (le_add_of_nonneg_right (sum_nonneg fun i _ => abs_nonneg _))
      rw [h1,Nat.cast_one,one_pow,pow_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (Int.one_le_abs hr)
    let Q := P.divX
    have he : P = X * Q := by simpa [hc] using (X_mul_divX_add P).symm
    have hdq : Q.natDegree = P.natDegree - 1 := natDegree_divX_eq_natDegree_tsub_one
    have hd' : 0 < Q.natDegree := by omega
    have hr' : |R P| = |Q.coeff 0|^2 * |R Q| := by rw [he]; exact R_X Q hd'
    have hq0 : Q.coeff 0 ≠ 0 := by
      intro hq
      rw [hq,abs_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hr'
      exact hr (abs_eq_zero.mp hr')
    have hqr : R Q ≠ 0 := by
      intro hq
      rw [hq,abs_zero,mul_zero] at hr'
      exact hr (abs_eq_zero.mp hr')
    have hm : mass P = mass Q := he ▸ (mass_X Q).symm
    have hi : |R Q| ≤ |R P| := by
      rw [hr']
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hq0))
    rw [hm,show P.natDegree = Q.natDegree+1 by omega,Nat.cast_add,Nat.cast_one]
    have hmq := mass_two Q hd' hq0
    have hmq0 : 0 ≤ mass Q := by omega
    exact promote hd' hmq (abs_nonneg _)
      ((base Q hd' hq0 hqr).trans (mul_le_mul_of_nonneg_left hi (by positivity)))
  · have hm : 1 ≤ mass P := le_trans (by norm_num : (1:ℤ) ≤ 2) (mass_two P hd hc)
    exact (base P hd hc hr).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hm) _)
        (pow_le_pow_right₀ hm (by omega : B+1 ≤ B+1+2)) _) (abs_nonneg _))

end OMA.R_mo_311632_R1_H1_R1
