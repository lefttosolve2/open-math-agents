/- Eighteen-runner research extensions. Append to a COPY of the verified
   LonelyRunnerInterval.lean. No new axioms; the geometric flag inequality
   and the unproved prime gates are explicitly hypotheses, not asserted facts.
   Mathematical work: Mohit Dutta with ChatGPT GPT-6.2 assistance.
   Flag method: J. Allikvere, arXiv:2609.02604v2, Theorem 3.8. -/

namespace LonelyRunner18Extensions

open LonelyRunnerInterval

-- Distances to all integers, equivalent to nearest-integer separation.
def Safe18 (V : Finset ℤ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ V, ∀ z : ℤ, (1:ℝ)/18 ≤ |(v:ℝ)*t-(z:ℝ)|

-- Modular speed-ratio witness; no assumptions about smaller runner counts.
theorem modular_speed_ratio (V : Finset ℤ) (q M N : ℤ)
    (hq : 0 < q) (hM : 0 < M) (hN : M ≤ N)
    (hv : ∀ v ∈ V, 0 < v ∧ v ≤ N)
    (hm : ∀ v ∈ V, q ∣ v → M ≤ v)
    (hbal : q*(M+N) ≤ 18*M) : Safe18 V := by
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hMR : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hNR : (M:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hsum : 0 < (M:ℝ)+(N:ℝ) := by linarith
  let D : ℝ := (q:ℝ)*((M:ℝ)+(N:ℝ))
  have hD : 0 < D := mul_pos hqR hsum
  let t : ℝ := 1/(q:ℝ)+1/D
  let α : ℝ := (M:ℝ)/D
  have hbalR : (q:ℝ)*((M:ℝ)+(N:ℝ)) ≤ 18*(M:ℝ) := by exact_mod_cast hbal
  have ha : (1:ℝ)/18 ≤ α := by
    apply (le_div_iff₀ hD).2
    dsimp [D]
    nlinarith
  have hsplit : (N:ℝ)/D = 1/(q:ℝ)-α := by
    dsimp [D, α]
    field_simp [ne_of_gt hqR, ne_of_gt hsum] <;> ring
  refine ⟨t, ?_⟩
  intro v hvV z
  have hv0 : (0:ℝ) < (v:ℝ) := by exact_mod_cast (hv v hvV).1
  have hvN : (v:ℝ) ≤ (N:ℝ) := by exact_mod_cast (hv v hvV).2
  let s : ℝ := (v:ℝ)/D
  let k : ℤ := v-q*z
  have hs0 : 0 ≤ s := (div_pos hv0 hD).le
  have hs1 : s ≤ 1/(q:ℝ)-α := by
    rw [← hsplit]
    exact div_le_div_of_nonneg_right hvN hD.le
  have he : (v:ℝ)*t-(z:ℝ) = (k:ℝ)/(q:ℝ)+s := by
    dsimp [t, k, s]
    push_cast
    field_simp [ne_of_gt hqR, ne_of_gt hD] <;> ring
  rw [he]
  apply ha.trans
  by_cases hk : k = 0
  · have hdiv : q ∣ v := ⟨z, sub_eq_zero.mp hk⟩
    have hMv : (M:ℝ) ≤ (v:ℝ) := by exact_mod_cast hm v hvV hdiv
    have hle : α ≤ s := div_le_div_of_nonneg_right hMv hD.le
    simpa [hk, abs_of_nonneg hs0] using hle
  · by_cases hkp : 0 < k
    · have hki : (1:ℤ) ≤ k := by omega
      have hkr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hki
      have hgap := div_le_div_of_nonneg_right hkr hqR.le
      linarith [le_abs_self ((k:ℝ)/(q:ℝ)+s)]
    · have hki : k ≤ -1 := by omega
      have hkr : (k:ℝ) ≤ (-1:ℝ) := by exact_mod_cast hki
      have hgap := div_le_div_of_nonneg_right hkr hqR.le
      have hh : (k:ℝ)/(q:ℝ) ≤ -(1/(q:ℝ)) := by
        rw [← neg_div]
        exact hgap
      linarith [neg_abs_le ((k:ℝ)/(q:ℝ)+s)]

-- An interval where the slow/safe group stays safe, plus the previously
-- kernel-checked waiting-time theorem for a group of two to nine speeds.
theorem asymmetric_interval (A : List ℝ) (v : ℝ) (vs : List ℝ)
    (t0 L R : ℝ) (hv : 0 < v) (hvs : ∀ w ∈ vs, 0 < w)
    (hmin : 2 ≤ (v::vs).length) (hmax : (v::vs).length ≤ 9)
    (hA : ∀ w ∈ A, 0 < w ∧ ∃ k : ℤ,
      (k:ℝ)+1/18 ≤ w*(t0-L) ∧ w*(t0+R) ≤ (k:ℝ)+17/18)
    (hlen : ((v::vs).map (fun w : ℝ => 1/w)).sum ≤ L+R) :
    ∃ t : ℝ, t0-L < t ∧ t < t0+R ∧
      ∀ w ∈ A++(v::vs), ∀ z : ℤ, (1:ℝ)/18 < |w*t-(z:ℝ)| := by
  obtain ⟨t, ht1, ht2, hB⟩ := runner_waiting_time_speeds v vs (t0-L) hv hvs hmin
  have ht3 : t < t0+R := by linarith
  refine ⟨t, ht1, ht3, ?_⟩
  intro w hw z
  rcases List.mem_append.mp hw with ha | hb
  · obtain ⟨hw0, k, hk1, hk2⟩ := hA w ha
    have h1 := mul_lt_mul_of_pos_left ht1 hw0
    have h2 := mul_lt_mul_of_pos_left ht3 hw0
    by_cases hzk : z ≤ k
    · have hz : (z:ℝ) ≤ (k:ℝ) := by exact_mod_cast hzk
      linarith [le_abs_self (w*t-(z:ℝ))]
    · have hz : (k:ℝ)+1 ≤ (z:ℝ) := by
        have h : k+1 ≤ z := by omega
        exact_mod_cast h
      linarith [neg_abs_le (w*t-(z:ℝ))]
  · have hnr : (((v::vs).length : ℕ):ℝ) ≤ 9 := by exact_mod_cast hmax
    have hn0 : (0:ℝ) < (((v::vs).length : ℕ):ℝ) := by positivity
    have hd : (1:ℝ)/18 ≤ 1/(2*((v::vs).length:ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*((v::vs).length:ℝ))).2
      linarith
    exact hd.trans_lt (hB w hb z)

-- Prime-19 singleton lifting: if exactly one runner is near the origin
-- at a/19, the signed shift repairs it when N <= 17*w.
-- The residue hypotheses are exact integer inequalities, not a prime gate claim.
theorem prime19_singleton (V : Finset ℤ) (a w N k σ : ℤ)
    (hw : 0 < w) (hN : N ≤ 17*w)
    (hV : ∀ v ∈ V, 0 < v ∧ v ≤ N)
    (hsig : σ = 1 ∨ σ = -1) (hk : a*w = 19*k+σ)
    (hother : ∀ v ∈ V, v ≠ w → ∀ z : ℤ, 2 ≤ |a*v-19*z|) : Safe18 V := by
  have hwR : (0:ℝ) < (w:ℝ) := by exact_mod_cast hw
  have hNR : (N:ℝ) ≤ 17*(w:ℝ) := by exact_mod_cast hN
  have hkR : (a:ℝ)*(w:ℝ) = 19*(k:ℝ)+(σ:ℝ) := by exact_mod_cast hk
  have hsabs : |(σ:ℝ)| = 1 := by rcases hsig with h|h <;> simp [h]
  let δ : ℝ := (σ:ℝ)/(342*(w:ℝ))
  let t : ℝ := (a:ℝ)/19+δ
  have hwt : (w:ℝ)*t = (k:ℝ)+(σ:ℝ)/18 := by
    dsimp [t, δ]
    have hδ : (w:ℝ)*((σ:ℝ)/(342*(w:ℝ))) = (σ:ℝ)/342 := by
      field_simp [ne_of_gt hwR] <;> ring
    rw [mul_add, hδ]
    nlinarith [hkR]
  refine ⟨t, ?_⟩
  intro v hv z
  by_cases hvw : v = w
  · subst v
    rw [hwt]
    rcases hsig with h|h
    · rw [h]; push_cast
      by_cases hzk : z ≤ k
      · have hz : (z:ℝ) ≤ (k:ℝ) := by exact_mod_cast hzk
        linarith [le_abs_self ((k:ℝ)+(1:ℝ)/18-(z:ℝ))]
      · have hz : (k:ℝ)+1 ≤ (z:ℝ) := by
          have hh : k+1 ≤ z := by omega
          exact_mod_cast hh
        linarith [neg_abs_le ((k:ℝ)+(1:ℝ)/18-(z:ℝ))]
    · rw [h]; push_cast
      by_cases hzk : k ≤ z
      · have hz : (k:ℝ) ≤ (z:ℝ) := by exact_mod_cast hzk
        linarith [neg_abs_le ((k:ℝ)+(-1:ℝ)/18-(z:ℝ))]
      · have hz : (z:ℝ)+1 ≤ (k:ℝ) := by
          have hh : z+1 ≤ k := by omega
          exact_mod_cast hh
        linarith [le_abs_self ((k:ℝ)+(-1:ℝ)/18-(z:ℝ))]
  · have hv0 : (0:ℝ) < (v:ℝ) := by exact_mod_cast (hV v hv).1
    have hvN : (v:ℝ) ≤ (N:ℝ) := by exact_mod_cast (hV v hv).2
    have hres : (2:ℝ) ≤ |(a:ℝ)*(v:ℝ)-19*(z:ℝ)| := by
      exact_mod_cast hother v hv hvw z
    let x : ℝ := (v:ℝ)*((a:ℝ)/19)-(z:ℝ)
    let y : ℝ := (v:ℝ)*δ
    have hxe : 19*x = (a:ℝ)*(v:ℝ)-19*(z:ℝ) := by dsimp [x]; ring
    rw [← hxe, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 19)] at hres
    have hy : |y| ≤ (17:ℝ)/342 := by
      dsimp [y, δ]
      rw [abs_mul, abs_div, hsabs, abs_of_pos hv0,
        abs_of_pos (by positivity : (0:ℝ)<342*(w:ℝ))]
      rw [show (v:ℝ)*(1/(342*(w:ℝ))) = (v:ℝ)/(342*(w:ℝ)) by ring]
      apply (div_le_iff₀ (by positivity : 0<342*(w:ℝ))).2
      linarith
    have htri : |x| ≤ |x+y|+|y| := by
      calc
        |x| = |(x+y)-y| := by rw [add_sub_cancel_right]
        _ ≤ |x+y|+|y| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x+y) (-y)
    have ht : (v:ℝ)*t-(z:ℝ) = x+y := by dsimp [t,x,y]; ring
    rw [ht]
    linarith

-- Exact flag constants and a finite, rational shape-bound certificate.
def flagB (j : ℕ) : ℚ := (2*(j:ℚ)/(18*(18-(j:ℚ))))^2
def flagC (j : ℕ) : ℚ := flagB (j+1)-flagB j

theorem flag_ratio_check : ∀ i : Fin 15, (4:ℚ)/3 < flagC (i.val+1)/flagC i.val := by
  decide +kernel

theorem flag_constant_check : (List.range 16 |>.map flagC).prod =
    (12284840569:ℚ)/1891874009617192087541004654473009185161216000000 := by
  decide +kernel

def shapeQ (u : ℝ) : ℝ := 1+2*u-u^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_cell_certificate : ∀ i : Fin 2000,
    (31/20:ℚ)^17 * (((i.val:ℚ)+1)/2000)^2 <
    (1+2*((i.val:ℚ)/2000)-((i.val:ℚ)/2000)^2)^17 := by
  decide +kernel

-- No calculus: compare each cell's increasing numerator with its upper endpoint.
theorem shape_polynomial_bound (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (31/20:ℝ)^17*u^2 < shapeQ u^17 := by
  by_cases he : u = 1
  · subst u; norm_num [shapeQ]
  have hu' : u < 1 := lt_of_le_of_ne hu1 he
  let k : ℤ := ⌊2000*u⌋
  have hk0 : 0 ≤ k := by
    change 0 ≤ ⌊2000*u⌋
    exact Int.floor_nonneg.mpr (by linarith)
  have hkl : (k:ℝ) ≤ 2000*u := Int.floor_le _
  have hkr : 2000*u < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hkltR : (k:ℝ) < 2000 := hkl.trans_lt (by linarith)
  have hklt : k < 2000 := by exact_mod_cast hkltR
  have hnat : k.toNat < 2000 := by omega
  let i : Fin 2000 := ⟨k.toNat, hnat⟩
  have hik : (i.val:ℝ) = (k:ℝ) := by
    have h : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk0
    exact_mod_cast h
  let l : ℝ := (i.val:ℝ)/2000
  let r : ℝ := ((i.val:ℝ)+1)/2000
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hlu : l ≤ u := by dsimp [l]; rw [hik]; linarith
  have hur : u ≤ r := by dsimp [r]; rw [hik]; linarith
  have hcell : (31/20:ℝ)^17*r^2 < shapeQ l^17 := by
    dsimp [r,l,shapeQ]
    have hc :=
      (Rat.cast_lt (K := ℝ)).2
        (shape_cell_certificate i)
    push_cast at hc
    exact hc
  have hq0 : 0 ≤ shapeQ l := by
    unfold shapeQ
    nlinarith [mul_nonneg hl0 (show 0 ≤ 2-l by linarith)]
  have hq : shapeQ l ≤ shapeQ u := by
    unfold shapeQ
    nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (show 0 ≤ 2-u-l by linarith)]
  have hu2 : u^2 ≤ r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hur) (show 0 ≤ r+u by linarith)]
  have hpow : shapeQ l^17 ≤ shapeQ u^17 := pow_le_pow_left₀ hq0 hq _
  exact (mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ (31/20:ℝ)^17)).trans_lt (hcell.trans_le hpow)

-- The following is a CONDITIONAL arithmetic reduction of Allikvere's
-- geometric flag bound. It does not prove that bound in Lean.
def flagNumerator : ℕ := 12284840569
def flagDenominator : ℕ := 1891874009617192087541004654473009185161216000000

theorem exact_flag_budget (P : ℕ)
    (hflag : P^2*flagNumerator^17*31^272 < flagDenominator^17*20^272) :
    P < 10^299 := by
  have hc : flagDenominator^17*20^272 < (10^299:ℕ)^2*flagNumerator^17*31^272 := by
    decide +kernel
  by_contra! h
  have hp : (10^299:ℕ)^2 ≤ P^2 := Nat.pow_le_pow_left h 2
  have hm := Nat.mul_le_mul_right (31^272) (Nat.mul_le_mul_right (flagNumerator^17) hp)
  exact (not_lt_of_ge (hc.le.trans hm)) hflag

-- Pairwise-coprime divisors, including the small-divisor factor.
def gatePrimes : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
def gateFactors : List ℕ := 12252240 :: gatePrimes

def coprimeChain : List ℕ → Bool
  | [] => true
  | p::ps => decide (Nat.Coprime p ps.prod) && coprimeChain ps

theorem chain_product_dvd (ps : List ℕ) (P : ℕ)
    (hc : coprimeChain ps = true) (hd : ∀ p ∈ ps, p ∣ P) : ps.prod ∣ P := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h : Nat.Coprime p ps.prod ∧ coprimeChain ps = true := by
      simpa only [coprimeChain, Bool.and_eq_true, decide_eq_true_eq] using hc
    have hp : p ∣ P := hd p (by simp)
    have ht : ps.prod ∣ P := ih h.2 (fun q hq => hd q (by simp [hq]))
    exact h.1.mul_dvd_of_dvd_of_dvd hp ht

theorem gate_count : gatePrimes.length = 121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gate_coprime : coprimeChain gateFactors = true := by decide +kernel

theorem gate_product_large : (10^299:ℕ) < gateFactors.prod := by decide +kernel

theorem prime_budget_contradiction (P : ℕ) (hp : 0 < P)
    (hflag : P^2*flagNumerator^17*31^272 < flagDenominator^17*20^272)
    (hsmall : 12252240 ∣ P) (hgates : ∀ p ∈ gatePrimes, p ∣ P) : False := by
  have hd : ∀ p ∈ gateFactors, p ∣ P := by
    intro p hp'
    change p ∈ 12252240 :: gatePrimes at hp'
    rcases List.mem_cons.mp hp' with he|ht
    · subst p; exact hsmall
    · exact hgates p ht
  have hdiv := chain_product_dvd gateFactors P gate_coprime hd
  have hlow := Nat.le_of_dvd hp hdiv
  exact (not_lt_of_ge (gate_product_large.le.trans hlow)) (exact_flag_budget P hflag)


-- Small-divisor sieve and the product 16*9*5*7*11*13*17.
def Safe18List (vs : List ℕ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ vs, ∀ z : ℤ, (1:ℝ)/18 ≤ |(v:ℝ)*t-(z:ℝ)|

theorem missing_divisor_witness (vs : List ℕ) (q : ℕ)
    (hq : 0 < q) (hq18 : q ≤ 18)
    (hn : ∀ v ∈ vs, ¬ q ∣ v) : Safe18List vs := by
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hq18R : (q:ℝ) ≤ 18 := by exact_mod_cast hq18
  have hδ : (1:ℝ)/18 ≤ 1/(q:ℝ) := by
    apply (le_div_iff₀ hqR).2
    linarith
  refine ⟨1/(q:ℝ), ?_⟩
  intro v hv z
  let k : ℤ := (v:ℤ)-(q:ℤ)*z
  have hk : k ≠ 0 := by
    intro hz
    have hd : (q:ℤ) ∣ (v:ℤ) := ⟨z, sub_eq_zero.mp hz⟩
    exact hn v hv (by exact_mod_cast hd)
  have he : (v:ℝ)*(1/(q:ℝ))-(z:ℝ) = (k:ℝ)/(q:ℝ) := by
    dsimp [k]
    push_cast
    field_simp [ne_of_gt hqR] <;> ring
  rw [he]
  apply hδ.trans
  by_cases hpos : 0 < k
  · have hi : (1:ℤ) ≤ k := by omega
    have hr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hi
    exact (div_le_div_of_nonneg_right hr hqR.le).trans (le_abs_self _)
  · have hi : k ≤ -1 := by omega
    have hr : (k:ℝ) ≤ (-1:ℝ) := by exact_mod_cast hi
    have hh : (k:ℝ)/(q:ℝ) ≤ -(1/(q:ℝ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hr hqR.le
    linarith [neg_abs_le ((k:ℝ)/(q:ℝ))]

theorem member_dvd_product (p : ℕ) (vs : List ℕ)
    (h : ∃ v ∈ vs, p ∣ v) : p ∣ vs.prod := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    obtain ⟨w, hw, hd⟩ := h
    rw [List.prod_cons]
    rcases List.mem_cons.mp hw with he|ht
    · subst w; exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (ih ⟨w, ht, hd⟩) _

def smallFactors : List ℕ := [16,9,5,7,11,13,17]

theorem small_divisor_factor (vs : List ℕ) (hbad : ¬ Safe18List vs) :
    12252240 ∣ vs.prod := by
  have hc : coprimeChain smallFactors = true := by decide +kernel
  have he : smallFactors.prod = 12252240 := by decide +kernel
  rw [← he]
  apply chain_product_dvd smallFactors vs.prod hc
  intro q hq
  have hb : 0 < q ∧ q ≤ 18 := by
    simp [smallFactors] at hq
    omega
  apply member_dvd_product q vs
  by_contra! hn
  exact hbad (missing_divisor_witness vs q hb.1 hb.2 hn)

theorem modular_ratio_necessary (V : Finset ℤ) (q M N : ℤ)
    (hbad : ¬ Safe18 V) (hq : 0 < q) (hM : 0 < M) (hN : M ≤ N)
    (hv : ∀ v ∈ V, 0 < v ∧ v ≤ N)
    (hm : ∀ v ∈ V, q ∣ v → M ≤ v) : 18*M < q*(M+N) := by
  by_contra! h
  exact hbad (modular_speed_ratio V q M N hq hM hN hv hm h)

theorem conditional_eighteen (vs : List ℕ) (hp : 0 < vs.prod)
    (hflag : ¬ Safe18List vs →
      vs.prod^2*flagNumerator^17*31^272 < flagDenominator^17*20^272)
    (hgates : ¬ Safe18List vs → ∀ p ∈ gatePrimes, p ∣ vs.prod) : Safe18List vs := by
  by_contra hbad
  exact prime_budget_contradiction vs.prod hp (hflag hbad)
    (small_divisor_factor vs hbad) (hgates hbad)

end LonelyRunner18Extensions

#print axioms LonelyRunner18Extensions.modular_speed_ratio
#print axioms LonelyRunner18Extensions.asymmetric_interval
#print axioms LonelyRunner18Extensions.prime19_singleton
#print axioms LonelyRunner18Extensions.flag_ratio_check
#print axioms LonelyRunner18Extensions.flag_constant_check
#print axioms LonelyRunner18Extensions.shape_polynomial_bound
#print axioms LonelyRunner18Extensions.exact_flag_budget
#print axioms LonelyRunner18Extensions.gate_coprime
#print axioms LonelyRunner18Extensions.gate_product_large
#print axioms LonelyRunner18Extensions.prime_budget_contradiction

#print axioms LonelyRunner18Extensions.missing_divisor_witness
#print axioms LonelyRunner18Extensions.small_divisor_factor
#print axioms LonelyRunner18Extensions.modular_ratio_necessary
#print axioms LonelyRunner18Extensions.conditional_eighteen
