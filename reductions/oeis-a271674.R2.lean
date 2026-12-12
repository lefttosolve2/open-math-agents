import OMAStatements.S_oeis_a271674
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/239292
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/243595
/- Specialize shubhamphal's moment pencil to d=11. The two steps are
   (1) the walks realize an explicit 37-state system
   (2) this system implies a bounded 27th-order differential equation.
   No walk counts occur in step 2. For the recurrence conclusion we adapt
   survexman's extraction proof (second Source above).

   Row data express d(n+1) w[n+1] = A w[n+1] + (n+1) B w[n].
   d is the last decimal digit (common denominator). The previous two digits
   give a block width b. Split the remaining number into base 2^b digits x
   and subtract 2^(b-1). Each signed block is 74c+j, for coefficient c at
   column j of [A | B]. These 37 sparse rows are the same in both steps.
   The P-recursive conclusion concerns unnormalized walk counts. -/

namespace OMA.R_oeis_a271674_R2


/-! D-finite ⇒ P-recursive: if `∑_{i ≤ 27} q_i(z) D^i (∑ c n z^n) = 0` with `q_27 ≠ 0`, then
`c` satisfies a recurrence with polynomial coefficients and nonzero top coefficient.
Coefficient of `z^(n+d)` (`d` = max degree of the `q_i`) gives, for the shift `t = d - j + i`,
the polynomial `∑ q_{i,j} (X + d - j + 1)⋯(X + d - j + i)`; the shift from the leading
coefficient of `q_27` has nonzero `X^27`-coefficient; cut at the top nonzero shift. -/

open PowerSeries Finset


private theorem pRec11 :
  ∀ c : ℕ → ℚ, ∀ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 →
    ∑ i : Fin 28, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] (PowerSeries.mk c) = 0 →
    ∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * c (n + i) = 0 := by
  let rp (i : ℕ) (a : ℚ) : Polynomial ℚ :=
    ∏ l ∈ range i, (Polynomial.X + Polynomial.C (a + l))

  have rp_eval (i n m : ℕ) : (rp i (m : ℚ)).eval (n : ℚ) = ((n + m).ascFactorial i : ℚ) := by
    dsimp only [rp]
    rw [Polynomial.eval_prod, Nat.ascFactorial_eq_prod_range]
    push_cast
    refine prod_congr rfl fun l _ => ?_
    simp; ring

  have rp_monic (i : ℕ) (a : ℚ) : (rp i a).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

  have rp_natDegree (i : ℕ) (a : ℚ) : (rp i a).natDegree = i := by
    dsimp only [rp]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

  have coeff_identity (K : ℕ) (c : ℕ → ℚ) (q : Fin (K+1) → Polynomial ℚ) (d : ℕ)
      (hd : ∀ i, (q i).natDegree ≤ d)
      (h : ∑ i : Fin (K+1), (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] (PowerSeries.mk c) = 0)
      (n : ℕ) :
      ∑ i : Fin (K+1), ∑ j ∈ range (d+1),
        (q i).coeff j * ((n + (d - j) + 1).ascFactorial i : ℚ) * c (n + (d - j) + i) = 0 := by
    have h2 := congrArg (PowerSeries.coeff (n + d)) h
    rw [map_sum, map_zero] at h2
    rw [← h2]
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j m => coeff j (q i : PowerSeries ℚ) * coeff m ((derivative ℚ)^[(i : ℕ)] (mk c)))]
    have hsplit : range (n + d + 1) = range (d + 1) ∪ (Ico (d+1) (n + d + 1)) := by
      ext x; simp; omega
    rw [hsplit, sum_union (by intro s h1 h2 x hx; have := h1 hx; have := h2 hx; simp_all; omega)]
    have hz : ∑ x ∈ Ico (d + 1) (n + d + 1),
        coeff x (q i : PowerSeries ℚ) * coeff (n + d - x) ((derivative ℚ)^[(i : ℕ)] (mk c)) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt, zero_mul]
      simp at hx; have := hd i; omega
    rw [hz, add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp at hj
    rw [Polynomial.coeff_coe, coeff_iterate_derivative, coeff_mk]
    have e1 : n + d - j = n + (d - j) := by omega
    rw [e1]; ring

  let PP (K d : ℕ) (q : Fin (K+1) → Polynomial ℚ) (t : ℕ) : Polynomial ℚ :=
    ∑ i : Fin (K+1), ∑ j ∈ range (d+1),
      if d - j + (i : ℕ) = t then Polynomial.C ((q i).coeff j) * rp i ((d - j + 1 : ℕ) : ℚ) else 0

  have PP_rec (K : ℕ) (c : ℕ → ℚ) (q : Fin (K+1) → Polynomial ℚ) (d : ℕ)
      (hd : ∀ i, (q i).natDegree ≤ d)
      (h : ∑ i : Fin (K+1), (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] (PowerSeries.mk c) = 0)
      (n : ℕ) :
      ∑ t ∈ range (d + K + 1), (PP K d q t).eval (n : ℚ) * c (n + t) = 0 := by
    rw [← coeff_identity K c q d hd h n]
    have step : ∀ t, (PP K d q t).eval (n : ℚ) * c (n + t) =
        ∑ i : Fin (K+1), ∑ j ∈ range (d+1), if d - j + (i : ℕ) = t then
          (q i).coeff j * ((n + (d - j) + 1).ascFactorial i : ℚ) * c (n + (d - j) + i) else 0 := by
      intro t
      simp only [PP, Polynomial.eval_finsetSum, sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [Polynomial.eval_mul, Polynomial.eval_C, rp_eval]
        have e1 : n + (d - j + 1) = n + (d - j) + 1 := by omega
        have e2 : n + t = n + (d - j) + i := by omega
        rw [e1, e2]
      · simp
    simp only [step]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_ite_eq]
    simp at hj
    have : d - j + (i : ℕ) ∈ range (d + K + 1) := by
      simp; have := i.isLt; omega
    rw [if_pos this]

  have PP_ne (K : ℕ) (q : Fin (K+1) → Polynomial ℚ) (d j0 : ℕ) (hj0 : j0 ≤ d)
      (hq : (q (Fin.last K)).coeff j0 ≠ 0) : PP K d q (d - j0 + K) ≠ 0 := by
    intro hP
    have h2 := congrArg (fun p => Polynomial.coeff p K) hP
    simp only [PP, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h2
    rw [Fintype.sum_eq_single (Fin.last K)] at h2
    · rw [sum_eq_single j0] at h2
      · rw [if_pos (by simp), Polynomial.coeff_C_mul] at h2
        have hm := rp_monic K (((d - j0 + 1 : ℕ) : ℚ))
        have : (rp K (((d - j0 + 1 : ℕ) : ℚ))).coeff K = 1 := by
          have := hm.coeff_natDegree; rwa [rp_natDegree] at this
        simp only [Fin.val_last] at h2
        rw [this, mul_one] at h2
        exact hq h2
      · intro j hj hne
        simp at hj
        rw [if_neg (by simp; omega)]; simp
      · intro h; simp at h; omega
    · intro i hi
      refine sum_eq_zero fun j _ => ?_
      split_ifs
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (p := rp i _), mul_zero]
        rw [rp_natDegree]
        have h1 := i.isLt
        have h3 : (i : ℕ) ≠ K := fun h => hi (Fin.ext (by simp [h]))
        omega
      · rfl

  have trunc (R : ℕ) (P : ℕ → Polynomial ℚ) (c : ℕ → ℚ) (t0 : ℕ) (ht0 : t0 ≤ R) (hP : P t0 ≠ 0)
      (h : ∀ n : ℕ, ∑ t ∈ range (R+1), (P t).eval (n : ℚ) * c (n + t) = 0) :
      ∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
        ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * c (n + i) = 0 := by
    classical
    set r := Nat.findGreatest (fun t => P t ≠ 0) R with hrdef
    have hr : P r ≠ 0 := Nat.findGreatest_spec (P := fun t => P t ≠ 0) ht0 hP
    have hrR : r ≤ R := Nat.findGreatest_le R
    refine ⟨r, fun i => P i, by simpa using hr, fun n => ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun i => (P i).eval (n : ℚ) * c (n + i)) (r+1)]
    rw [← h n, ← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ R + 1)]
    have hz : ∑ k ∈ Ico (r + 1) (R + 1), (P k).eval (n : ℚ) * c (n + k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      simp at hk
      have : ¬ (P k ≠ 0) :=
        Nat.findGreatest_is_greatest (P := fun t => P t ≠ 0) (n := R) (by omega) (by omega)
      simp [not_not.mp this]
    rw [hz, add_zero]

  intro c q hq h
  set d := univ.sup (fun i => (q i).natDegree)
  have hd : ∀ i, (q i).natDegree ≤ d := fun i => le_sup (f := fun i => (q i).natDegree) (mem_univ i)
  have hj0 : (q (Fin.last 27)).coeff (q 27).natDegree ≠ 0 := by
    show (q 27).leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hq
  exact trunc (d + 27) (PP 27 d q) c (d - (q 27).natDegree + 27) (by omega)
    (PP_ne 27 q d _ (hd 27) hj0) (PP_rec 27 c q d hd h)


def H1 : Prop :=
  ∃ w : ℕ → Fin 37 → ℚ, (∀ n, w n 0 = (OMA.S_oeis_a271674.a n : ℚ)) ∧
  (∀ i, w 0 i = if i=0 then 1 else 0) ∧
  ∀ (n : ℕ) (i : Fin 37),
    let p := ([1056737547436174171,500999106487131,160846614052687853804192374712141,20894639810353081142927048294329151,2688174144695930088834131953221562161,343079541432520725206809823350554555171,5944960201661477306339574411516456427663831121811623391935391995278894642366059355684531861443847837117533367960902716965434105456460935169221,128359097893230677397209131,2283826242852522072651242389068938141,621674000669817809609950326717758011151,165802671742162294214157204791658772460161,330701834689394287712568357502383517171,1911842803154455676491121,2261959367242715353609922988988696142,8998334531607342776093321300693131,166981323525375494780500217001864426026162,529079805238485200435039161,115045591895414929369372133,2263227095656918256426558690071677143,2333870009211731124057373079293918143,2571701246532987243619163928554303163,8434661118442655351510145144,9015891459352669361286906390374132,2405492345675392742318546824497395144,514954983264663935194141,31253487781794136221111,2335800228540731942637157809604558145,152603105439583094378695917791145,134531403116649182823413133,640416801603690927019159183617073082156,531307852818769742815143,588085566901624585443254204157,19912875978078231391947535881853157,596548220608465582153733759158,18439661829293458206132,18547575176961034030105159,5505479121] : List ℕ)[i.val]?.getD 0
    let b := p / 10 % 100
    (p%10:ℕ)*((n:ℚ)+1)*w (n+1) i =
      ((Nat.digits (2^b) (p/1000)).map fun x =>
        let z := (x:ℤ)-2^(b-1)
        let j : Fin 37 := Fin.ofNat 37 (z%37).toNat
        ((z/74:ℤ):ℚ)*(if z%74<37 then w (n+1) j else ((n:ℚ)+1)*w n j)).sum

def H2 : Prop :=
  ∀ w : ℕ → Fin 37 → ℚ, (∀ i, w 0 i = if i=0 then 1 else 0) →
  (∀ (n : ℕ) (i : Fin 37),
    let p := ([1056737547436174171,500999106487131,160846614052687853804192374712141,20894639810353081142927048294329151,2688174144695930088834131953221562161,343079541432520725206809823350554555171,5944960201661477306339574411516456427663831121811623391935391995278894642366059355684531861443847837117533367960902716965434105456460935169221,128359097893230677397209131,2283826242852522072651242389068938141,621674000669817809609950326717758011151,165802671742162294214157204791658772460161,330701834689394287712568357502383517171,1911842803154455676491121,2261959367242715353609922988988696142,8998334531607342776093321300693131,166981323525375494780500217001864426026162,529079805238485200435039161,115045591895414929369372133,2263227095656918256426558690071677143,2333870009211731124057373079293918143,2571701246532987243619163928554303163,8434661118442655351510145144,9015891459352669361286906390374132,2405492345675392742318546824497395144,514954983264663935194141,31253487781794136221111,2335800228540731942637157809604558145,152603105439583094378695917791145,134531403116649182823413133,640416801603690927019159183617073082156,531307852818769742815143,588085566901624585443254204157,19912875978078231391947535881853157,596548220608465582153733759158,18439661829293458206132,18547575176961034030105159,5505479121] : List ℕ)[i.val]?.getD 0
    let b := p / 10 % 100
    (p%10:ℕ)*((n:ℚ)+1)*w (n+1) i =
      ((Nat.digits (2^b) (p/1000)).map fun x =>
        let z := (x:ℤ)-2^(b-1)
        let j : Fin 37 := Fin.ofNat 37 (z%37).toNat
        ((z/74:ℤ):ℚ)*(if z%74<37 then w (n+1) j else ((n:ℚ)+1)*w n j)).sum) →
  ∃ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 409) ∧
    ∑ i : Fin 28, (q i : PowerSeries ℚ) *
      (derivative ℚ)^[(i : ℕ)] (mk fun n => w n 0 / 220 ^ n) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271674.main := by
  rintro ⟨w, hw, hw0, hs⟩ hc
  obtain ⟨q, hq27, hdeg, he⟩ := hc w hw0 hs
  have hode : ∑ i : Fin 28, (q i : PowerSeries ℚ) *
      (derivative ℚ)^[(i : ℕ)] OMA.S_oeis_a271674.P = 0 := by
    simpa only [hw, OMA.S_oeis_a271674.P] using he
  refine ⟨⟨q, hq27, hdeg, hode⟩, ?_⟩
  obtain ⟨r, p, hp, hrec⟩ :=
    pRec11 (fun n => (OMA.S_oeis_a271674.a n : ℚ) / 220 ^ n) q hq27 hode
  refine ⟨r, fun i => Polynomial.C ((220 : ℚ) ^ (r - (i : ℕ))) * p i, ?_, fun n => ?_⟩
  · simpa using hp
  · have h := congrArg (· * (220 : ℚ) ^ (n + r)) (hrec n)
    simp only [sum_mul, zero_mul] at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Fin.is_le i
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    have e : (220 : ℚ) ^ (n + r) = 220 ^ (n + (i : ℕ)) * 220 ^ (r - (i : ℕ)) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    field_simp

end OMA.R_oeis_a271674_R2

