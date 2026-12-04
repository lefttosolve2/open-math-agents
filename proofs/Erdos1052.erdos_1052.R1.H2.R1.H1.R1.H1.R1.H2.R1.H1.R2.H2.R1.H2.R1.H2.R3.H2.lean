import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R3.H2

A valuation-priced upper bound for `∏ (1 + 1/q)`. The equation gives `∏ (1+1/q) ≥ 1.13` and the ledger
`∏ (q+1) ∣ 2^a * K * ∏ q` with odd supply `K = 3^5 * 19` (the factor `257` of `2^m+1` cancels).
Each prime `r` gets a price `c r` (`r/(r-1)` by default, `c 3`, `c 19` chosen), each `q` pays
`(1+1/q) c q ≤ s q * ∏ c f ^ v_f(q+1)`; multiplying gives `∏ (1+1/q) ≤ ∏ s * ∏_{f ∣ K} c f ^ v_f(K)`.
A `q` with an odd prime factor `f ∉ {3,19}` of `q+1` pays with `q ≥ 2f-1`; the others have
`q+1 = 2^x 3^y 19^z` and are priced by a short table, a uniform threshold, or the Mersenne tail.
If `53 ∈ Q`, the primes `47` and `53` are removed first (supply `3 * 19 * 47 * 53`).
The dual-pricing lemmas `primeProductVal`, `valuationBudget`, `multiplicativeDual` are copied from the merged
reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2`; `B_anti`,
`tail_bound`, `two_mul_le`, `mersenne_small` are the merged ancestor's (`R1.H2.R1.H1.R1`).
-/

namespace OMA.P_Erdos1052_least47
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti tail_bound two_mul_le mersenne_small)

theorem primeProductVal (R : Finset ℕ) (pr : ∀q∈R,Nat.Prime q) (f : ℕ) :
    (∏q∈R,q).factorization f=if f∈R then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun q hq=>(pr q hq).ne_zero),Finsupp.finsetSum_apply]
  have single (q : ℕ) (hq : q∈R) : q.factorization f=if f=q then 1 else 0 := by
    rw [(pr q hq).factorization,Finsupp.single_apply]; simp [eq_comm]
  rw [sum_congr rfl single]
  simp

theorem valuationBudget {R : Finset ℕ} {K a : ℕ} (nz : K≠0) (pr : ∀q∈R,Nat.Prime q)
    (ledger : (∏q∈R,(q+1)) ∣ 2^a*K*(∏q∈R,q)) {f : ℕ} (fp : f.Prime) (odd : f≠2) :
    (∑q∈R,(q+1).factorization f) ≤ K.factorization f + (if f∈R then 1 else 0) := by
  have rs := prod_ne_zero_iff.mpr (fun q hq=>(pr q hq).ne_zero)
  have sp : (∏q∈R,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>Nat.succ_ne_zero q)
  have bp : (2:ℕ)^a≠0 := by positivity
  have v := (Nat.factorization_le_iff_dvd sp (Nat.mul_ne_zero (Nat.mul_ne_zero bp nz) rs)).mpr ledger f
  have z : (2^a).factorization f=0 := Nat.factorization_eq_zero_of_not_dvd (fun dv=>
    odd ((Nat.prime_dvd_prime_iff_eq fp Nat.prime_two).mp (fp.dvd_of_dvd_pow dv)))
  simpa only [Nat.factorization_prod (fun q _=>Nat.succ_ne_zero q),Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero bp nz) rs,Nat.factorization_mul bp nz,Finsupp.add_apply,
    primeProductVal R pr,z,zero_add] using v

theorem multiplicativeDual {R F : Finset ℕ} (sub : R⊆F) (v : ℕ→ℕ→ℕ) (extra e : ℕ→ℕ)
    (c w slack : ℕ→ℚ) (one : ∀r∈F,1≤c r) (wp : ∀p∈R,0≤w p) (sp : ∀p∈R,0≤ slack p)
    (ledger : ∀r∈F,(∑p∈R,v p r)≤extra r+(if r∈R then e r else 0))
    (each : ∀p∈R,w p*c p^e p≤ slack p*(∏r∈F,c r^v p r)) :
    (∏p∈R,w p)≤(∏p∈R,slack p)*(∏r∈F,c r^extra r) := by
  classical
  have rep : (∏r∈F,c r^(if r∈R then e r else 0))=∏r∈R,c r^e r := by
    have eq : F.filter (fun r=>r∈R)=R := by ext r; simpa only [mem_filter] using and_iff_right_of_imp (fun h=>sub h)
    calc
      _ = ∏r∈F,(if r∈R then c r^e r else 1) := prod_congr rfl (fun r _=>by split_ifs <;> simp_all)
      _ = ∏r∈F.filter (fun r=>r∈R),c r^e r := (prod_filter ..).symm
      _ = _ := by rw [eq]
  have cap : (∏p∈R,∏r∈F,c r^v p r)≤(∏r∈F,c r^extra r)*(∏p∈R,c p^e p) := by
    rw [prod_comm,←rep,←prod_mul_distrib]
    apply prod_le_prod
    · exact fun r hr=>prod_nonneg (fun _ _=>pow_nonneg (zero_le_one.trans (one r hr)) _)
    intro r hr
    rw [prod_pow_eq_pow_sum,←pow_add]
    exact pow_le_pow_right₀ (one r hr) (ledger r hr)
  have pos : (0:ℚ)<∏p∈R,c p^e p := prod_pos (fun p hp=>pow_pos (lt_of_lt_of_le zero_lt_one (one p (sub hp))) _)
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ∏p∈R,(w p*c p^e p) := (prod_mul_distrib).symm
    _ ≤ ∏p∈R,(slack p*(∏r∈F,c r^v p r)) := prod_le_prod
      (fun p hp=>mul_nonneg (wp p hp) (pow_nonneg (zero_le_one.trans (one p (sub hp))) _)) each
    _ = _ := prod_mul_distrib
    _ ≤ (∏p∈R,slack p)*((∏r∈F,c r^extra r)*(∏p∈R,c p^e p)) :=
      mul_le_mul_of_nonneg_left cap (prod_nonneg sp)
    _ = _ := by ring

/-- The priced product bound, for any prices `c ≥ 1`. -/
theorem dual {R : Finset ℕ} {K a : ℕ} (nz : K≠0) (oddK : ¬2∣K)
    (pr : ∀p∈R,p.Prime ∧ 3<p) (sep : ∀p∈R,¬p∣K)
    (led : (∏p∈R,(p+1))∣2^a*K*(∏p∈R,p)) (c slack : ℕ→ℚ) (one : ∀ r, 1 ≤ c r)
    (sp : ∀p∈R,0≤ slack p)
    (each : ∀p∈R,(1+1/(p:ℚ))*c p ≤ slack p*(∏f∈(p+1).primeFactors.erase 2,c f^(p+1).factorization f)) :
    (∏p∈R,(1+1/(p:ℚ)))≤(∏p∈R,slack p)*(∏r∈K.primeFactors,c r^K.factorization r) := by
  classical
  have oddShiftMem {p f : ℕ}
      (hp : p∈R) (hf : f∈(p+1).primeFactors.erase 2) : f∈R∪K.primeFactors := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hf
    obtain ⟨fp,dv,_⟩ := Nat.mem_primeFactors.mp mem
    by_contra no
    have out := not_or.mp (fun h=>no (mem_union.mpr h))
    have bound := valuationBudget nz (fun q h=>(pr q h).1) led fp odd
    have nk : ¬f∣K := fun h=>out.2 (Nat.mem_primeFactors.mpr ⟨fp,h,nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nk,if_neg out.1] at bound
    have val : 0 < (p+1).factorization f := fp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    have le := single_le_sum (f:=fun q : ℕ=>(q+1).factorization f) (fun _ _=>Nat.zero_le _) hp
    omega
  have cap := multiplicativeDual (subset_union_left (s₂:=K.primeFactors) : R⊆R∪K.primeFactors)
    (fun p r=>(p+1).factorization r) (fun r=>K.factorization r) (fun _=>1)
    c (fun p=>1+1/(p:ℚ)) slack (fun r _ => one r) (fun _ _=>by positivity) sp
  have led' (r) (hr : r∈R∪K.primeFactors) : (∑p∈R,(p+1).factorization r)≤
      K.factorization r + (if r∈R then 1 else 0) := by
    obtain h|h := mem_union.mp hr
    · exact valuationBudget nz (fun p hp=>(pr p hp).1) led (pr r h).1 (by have := (pr r h).2; omega)
    · exact valuationBudget nz (fun p hp=>(pr p hp).1) led (Nat.prime_of_mem_primeFactors h)
        (fun eq=>oddK (eq ▸ Nat.dvd_of_mem_primeFactors h))
  have each' : ∀p∈R,(1+1/(p:ℚ))*c p^1 ≤ slack p*(∏r∈R∪K.primeFactors,c r^(p+1).factorization r) := by
    intro p hp
    rw [pow_one]
    refine (each p hp).trans (mul_le_mul_of_nonneg_left ?_ (sp p hp))
    exact prod_le_prod_of_subset_of_one_le (fun f h=>oddShiftMem hp h)
      (fun f _=>pow_nonneg (zero_le_one.trans (one f)) _)
      (fun f _ _=>one_le_pow₀ (one f))
  have result := cap led' each'
  have dis : Disjoint R K.primeFactors := disjoint_left.mpr (fun q hq h=>sep q hq (Nat.dvd_of_mem_primeFactors h))
  have zero (q : ℕ) (hq : q∈R) : c q^K.factorization q=1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd (sep q hq),pow_zero]
  simpa only [prod_union dis,prod_eq_one zero,one_mul] using result


def w (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

noncomputable def cost (c3 c19 : ℚ) (r : ℕ) : ℚ :=
  if r = 3 then c3 else if r = 19 then c19 else if 2 ≤ r then (r:ℚ)/((r:ℚ)-1) else 1

theorem cost_one {c3 c19 : ℚ} (h3 : 1 ≤ c3) (h19 : 1 ≤ c19) (r : ℕ) : 1 ≤ cost c3 c19 r := by
  unfold cost
  split_ifs with a b d
  · exact h3
  · exact h19
  · have : (2:ℚ) ≤ r := by exact_mod_cast d
    rw [le_div_iff₀ (by linarith)]; linarith
  · exact le_refl _

theorem single_le {S : Finset ℕ} {g : ℕ → ℚ} (one : ∀ f ∈ S, 1 ≤ g f) {f : ℕ} (hf : f ∈ S) :
    g f ≤ ∏ x ∈ S, g x := by
  rw [← mul_prod_erase S g hf]
  exact le_mul_of_one_le_right (zero_le_one.trans (one f hf))
    (one_le_prod (fun r hr => one r (mem_of_mem_erase hr)))

/-- `q + 1` with odd part supported on `{3, 19}`. -/
theorem smooth_form {q : ℕ} (hsub : ∀ f ∈ (q+1).primeFactors.erase 2, f = 3 ∨ f = 19) :
    q + 1 = 2 ^ (q+1).factorization 2 * 3 ^ (q+1).factorization 3 * 19 ^ (q+1).factorization 19 := by
  have hs : (q+1).primeFactors ⊆ {2, 3, 19} := by
    intro f hf
    by_cases h2 : f = 2
    · simp [h2]
    · rcases hsub f (mem_erase.mpr ⟨h2, hf⟩) with h | h <;> simp [h]
  have e := Nat.factorization_prod_pow_eq_self (Nat.succ_ne_zero q)
  rw [Finsupp.prod, Nat.support_factorization] at e
  rw [prod_subset hs (fun p _ hp => by
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr
      ⟨?_, hd, Nat.succ_ne_zero q⟩)), pow_zero]
    · simp only [mem_insert, mem_singleton] at *
      rcases ‹p = 2 ∨ p = 3 ∨ p = 19› with rfl | rfl | rfl <;> norm_num)] at e
  rw [prod_insert (by decide), prod_insert (by decide), prod_singleton] at e
  rw [← mul_assoc] at e
  exact e.symm

theorem smooth_G {c3 c19 : ℚ} {q : ℕ} (hsub : ∀ f ∈ (q+1).primeFactors.erase 2, f = 3 ∨ f = 19) :
    (∏ f ∈ (q+1).primeFactors.erase 2, cost c3 c19 f ^ (q+1).factorization f) =
      c3 ^ (q+1).factorization 3 * c19 ^ (q+1).factorization 19 := by
  have hs : (q+1).primeFactors.erase 2 ⊆ {3, 19} := by
    intro f hf; rcases hsub f hf with h | h <;> simp [h]
  rw [prod_subset hs (fun p hp hpn => by
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hpn (mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr
      ⟨?_, hd, Nat.succ_ne_zero q⟩⟩)), pow_zero]
    · simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num
    · simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)]
  rw [prod_insert (by decide), prod_singleton]
  simp [cost]

open Classical in
/-- The slack: the table value, times the weight for a Mersenne prime past the threshold. -/
noncomputable def slack (H : ℕ) (t : ℕ → ℚ) (q : ℕ) : ℚ :=
  t q * (if (∃ j : ℕ, q + 1 = 2 ^ j) ∧ H ≤ q then w q else 1)

theorem w_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ w q := by
  unfold w
  have : (2:ℚ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]; linarith

theorem local_pay {c3 c19 : ℚ} {H : ℕ} {t : ℕ → ℚ} (hc3 : w H ≤ c3) (hc19 : w H ≤ c19)
    (one3 : 1 ≤ c3) (one19 : 1 ≤ c19) (H2 : 2 ≤ H) (tone : ∀ q, 1 ≤ t q)
    {q : ℕ} (qp : q.Prime) (q3 : 3 < q) (q19 : q ≠ 19)
    (small : (∀ f ∈ (q+1).primeFactors.erase 2, f = 3 ∨ f = 19) → q < H →
      w q ≤ t q * c3 ^ (q+1).factorization 3 * c19 ^ (q+1).factorization 19) :
    (1 + 1/(q:ℚ)) * cost c3 c19 q ≤
      slack H t q * ∏ f ∈ (q+1).primeFactors.erase 2, cost c3 c19 f ^ (q+1).factorization f := by
  have qq : (4:ℚ) ≤ q := by exact_mod_cast q3
  have hcq : cost c3 c19 q = (q:ℚ)/((q:ℚ)-1) := by
    unfold cost; rw [if_neg (by omega), if_neg q19, if_pos (by omega)]
  have lhs : (1 + 1/(q:ℚ)) * cost c3 c19 q = w q := by
    rw [hcq]; unfold w; field_simp
  rw [lhs]
  have one : ∀ r, 1 ≤ cost c3 c19 r := cost_one one3 one19
  have Gone : 1 ≤ ∏ f ∈ (q+1).primeFactors.erase 2, cost c3 c19 f ^ (q+1).factorization f :=
    one_le_prod (fun f _ => one_le_pow₀ (one f))
  have wq1 := w_ge_one (show 2 ≤ q by omega)
  have sone : 1 ≤ slack H t q := by
    unfold slack; split_ifs
    · exact one_le_mul_of_one_le_of_one_le (tone q) wq1
    · rw [mul_one]; exact tone q
  by_cases hex : ∃ f ∈ (q+1).primeFactors.erase 2, f ≠ 3 ∧ f ≠ 19
  · obtain ⟨f, hf, hf3, hf19⟩ := hex
    obtain ⟨odd, mem⟩ := mem_erase.mp hf
    obtain ⟨fp, dv, _⟩ := Nat.mem_primeFactors.mp mem
    have b2 := two_mul_le fp odd qp (by omega) dv
    have f2 := fp.two_le
    have h1 := B_anti (by omega : 2 ≤ 2*f-1) (by omega : 2*f-1 ≤ q)
    have hcf : cost c3 c19 f = (f:ℚ)/((f:ℚ)-1) := by
      unfold cost; rw [if_neg hf3, if_neg hf19, if_pos f2]
    have hwf : ((((2*f-1 : ℕ) : ℚ)) + 1)/(((2*f-1 : ℕ) : ℚ) - 1) = (f:ℚ)/((f:ℚ)-1) := by
      have ff : (2:ℚ) ≤ f := by exact_mod_cast f2
      rw [Nat.cast_sub (by omega)]; push_cast
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    have pos : 1 ≤ (q+1).factorization f := fp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    calc w q ≤ (f:ℚ)/((f:ℚ)-1) := by unfold w; rw [← hwf]; exact h1
      _ = cost c3 c19 f ^ 1 := by rw [pow_one, hcf]
      _ ≤ cost c3 c19 f ^ (q+1).factorization f := pow_le_pow_right₀ (one f) pos
      _ ≤ ∏ f ∈ (q+1).primeFactors.erase 2, cost c3 c19 f ^ (q+1).factorization f :=
          single_le (g := fun f => cost c3 c19 f ^ (q+1).factorization f)
            (fun f _ => one_le_pow₀ (one f)) hf
      _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans Gone) sone
  · push_neg at hex
    have hsub : ∀ f ∈ (q+1).primeFactors.erase 2, f = 3 ∨ f = 19 := by
      intro f hf; by_contra h; push_neg at h; exact h.2 (hex f hf h.1)
    rw [smooth_G hsub]
    set y := (q+1).factorization 3
    set z := (q+1).factorization 19
    by_cases hqH : q < H
    · have hs : slack H t q = t q := by
        unfold slack; rw [if_neg (by omega), mul_one]
      rw [hs, ← mul_assoc]; exact small hsub hqH
    · push_neg at hqH
      have wH := B_anti H2 hqH
      change w q ≤ w H at wH
      by_cases y0 : y = 0
      · by_cases z0 : z = 0
        · have hm : ∃ j : ℕ, q + 1 = 2 ^ j := ⟨(q+1).factorization 2, by
            have := smooth_form hsub; rw [← show y = (q+1).factorization 3 from rfl,
              ← show z = (q+1).factorization 19 from rfl, y0, z0] at this; simpa using this⟩
          have hs : slack H t q = t q * w q := by
            unfold slack; rw [if_pos ⟨hm, hqH⟩]
          rw [hs, y0, z0]; simp only [pow_zero, mul_one]
          exact le_mul_of_one_le_left (zero_le_one.trans wq1) (tone q)
        · have : c19 ≤ c3 ^ y * c19 ^ z := by
            calc c19 = 1 * c19 ^ 1 := by ring
              _ ≤ c3 ^ y * c19 ^ z := mul_le_mul (one_le_pow₀ one3) (pow_le_pow_right₀ one19 (by omega))
                  (by positivity) (by positivity)
          calc w q ≤ c3 ^ y * c19 ^ z := wH.trans (hc19.trans this)
            _ ≤ _ := le_mul_of_one_le_left (by positivity) sone
      · have : c3 ≤ c3 ^ y * c19 ^ z := by
          calc c3 = c3 ^ 1 * 1 := by ring
            _ ≤ c3 ^ y * c19 ^ z := mul_le_mul (pow_le_pow_right₀ one3 (by omega)) (one_le_pow₀ one19)
                (by positivity) (by positivity)
        calc w q ≤ c3 ^ y * c19 ^ z := wH.trans (hc3.trans this)
          _ ≤ _ := le_mul_of_one_le_left (by positivity) sone

theorem slack_prod {R : Finset ℕ} {H : ℕ} {t : ℕ → ℚ} {T : Finset ℕ} (pr : ∀ q ∈ R, q.Prime)
    (H127 : 127 < H) (tone : ∀ q, 1 ≤ t q) (tT : ∀ q, q ∉ T → t q = 1) :
    ∏ q ∈ R, slack H t q ≤ (∏ q ∈ T, t q) * (8192/8188) := by
  classical
  unfold slack
  rw [prod_mul_distrib]
  apply mul_le_mul _ _ (prod_nonneg (fun q _ => by
      split_ifs
      · exact zero_le_one.trans (w_ge_one (pr q ‹_›).two_le)
      · exact zero_le_one)) (prod_nonneg (fun q _ => zero_le_one.trans (tone q)))
  · rw [← prod_subset (inter_subset_left : R ∩ T ⊆ R) (fun x hx hn => tT x (fun h => hn (mem_inter.mpr ⟨hx, h⟩)))]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun q _ => zero_le_one.trans (tone q))
      (fun q _ _ => tone q)
  · rw [← prod_filter]
    have hb := tail_bound _ (R.filter (fun q => (∃ j : ℕ, q + 1 = 2 ^ j) ∧ H ≤ q)) 8191 rfl (by norm_num)
      (fun q hq => by
        obtain ⟨hR, ⟨j, hj⟩, hH⟩ := mem_filter.mp hq
        by_contra hlt; push_neg at hlt
        rcases mersenne_small (pr q hR) hj hlt with h | h | h | h <;> omega)
      (fun p hp q hq lt => by
        obtain ⟨-, ⟨i, hi⟩, -⟩ := mem_filter.mp hp
        obtain ⟨-, ⟨j, hj⟩, -⟩ := mem_filter.mp hq
        have hij : i < j := by
          by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
        rw [pow_succ] at this
        omega)
    unfold w
    exact hb.trans (le_of_eq (by norm_num))

theorem master {R : Finset ℕ} {K a : ℕ} (nz : K ≠ 0) (oddK : ¬ 2 ∣ K)
    (pr : ∀ p ∈ R, p.Prime ∧ 3 < p) (sep : ∀ p ∈ R, ¬ p ∣ K) (r19 : ∀ p ∈ R, p ≠ 19)
    (led : (∏ p ∈ R, (p+1)) ∣ 2^a * K * (∏ p ∈ R, p))
    {c3 c19 : ℚ} {H : ℕ} {t : ℕ → ℚ} {T : Finset ℕ} (hc3 : w H ≤ c3) (hc19 : w H ≤ c19)
    (one3 : 1 ≤ c3) (one19 : 1 ≤ c19) (H127 : 127 < H) (tone : ∀ q, 1 ≤ t q) (tT : ∀ q, q ∉ T → t q = 1)
    (small : ∀ q ∈ R, (∀ f ∈ (q+1).primeFactors.erase 2, f = 3 ∨ f = 19) → q < H → w q ≤ t q * c3 ^ (q+1).factorization 3 * c19 ^ (q+1).factorization 19) :
    (∏ p ∈ R, (1 + 1/(p:ℚ))) ≤
      ((∏ q ∈ T, t q) * (8192/8188)) * ∏ r ∈ K.primeFactors, cost c3 c19 r ^ K.factorization r := by
  have d := dual nz oddK pr sep led (cost c3 c19) (slack H t) (cost_one one3 one19)
    (fun p hp => by
      unfold slack; split_ifs
      · exact mul_nonneg (zero_le_one.trans (tone p)) (zero_le_one.trans (w_ge_one (pr p hp).1.two_le))
      · exact mul_nonneg (zero_le_one.trans (tone p)) zero_le_one)
    (fun p hp => local_pay hc3 hc19 one3 one19 (by omega) tone (pr p hp).1 (pr p hp).2 (r19 p hp)
      (small p hp))
  refine d.trans (mul_le_mul_of_nonneg_right (slack_prod (fun q hq => (pr q hq).1) H127 tone tT) ?_)
  exact prod_nonneg (fun r _ => pow_nonneg (zero_le_one.trans (cost_one one3 one19 r)) _)

theorem ledgerE {m : ℕ} {Q : Finset ℕ} (h8 : m % 16 = 8)
    (E : (2^m+1)*2097152*(∏q∈Q,(q+1)) = 2^(m+1)*1186569*(∏q∈Q,q)) :
    (∏q∈Q,(q+1)) ∣ 2^(m+1)*4617*(∏q∈Q,q) := by
  have h2m : 2^m = 256^(2*(m/16)+1) := by
    rw [show (256:ℕ) = 2^8 by norm_num, ← pow_mul]; congr 1; omega
  have hd : 256 + 1 ∣ 256^(2*(m/16)+1) + 1^(2*(m/16)+1) :=
    Odd.nat_add_dvd_pow_add_pow 256 1 ⟨m/16, rfl⟩
  rw [one_pow, ← h2m] at hd
  obtain ⟨X, hX⟩ := hd
  rw [hX] at E
  refine ⟨X * 2097152, ?_⟩
  have : 257 * (X * 2097152 * (∏q∈Q,(q+1))) = 257 * (2^(m+1)*4617*(∏q∈Q,q)) := by
    rw [show 257 * (2^(m+1)*4617*(∏q∈Q,q)) = 2^(m+1)*1186569*(∏q∈Q,q) by ring, ← E]; ring
  have := Nat.eq_of_mul_eq_mul_left (by norm_num) this
  rw [← this]; ring

theorem lowerE {m : ℕ} {Q : Finset ℕ} (hm : 128 ≤ m)
    (E : (2^m+1)*2097152*(∏q∈Q,(q+1)) = 2^(m+1)*1186569*(∏q∈Q,q)) (hQ : ∀ q ∈ Q, 0 < q) :
    113 * (∏q∈Q,q) ≤ 100 * (∏q∈Q,(q+1)) := by
  have hY : 1024 ≤ 2^m := by
    calc (1024:ℕ) = 2^10 := by norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have P0pos : 0 < ∏q∈Q,q := prod_pos hQ
  rw [pow_succ] at E
  generalize 2^m = Y at E hY
  generalize ∏q∈Q,q = P0 at E P0pos
  generalize ∏q∈Q,(q+1) = P1 at E
  by_contra h
  push_neg at h
  have h1 : 100*P1*((Y+1)*2097152) < 113*P0*((Y+1)*2097152) := Nat.mul_lt_mul_of_pos_right h (by positivity)
  have h2 : 100*P1*((Y+1)*2097152) = 237313800*Y*P0 := by
    rw [show 100*P1*((Y+1)*2097152) = 100*((Y+1)*2097152*P1) by ring, E]; ring
  rw [h2] at h1
  have h3 : 1024 * P0 ≤ Y * P0 := Nat.mul_le_mul_right P0 hY
  nlinarith

theorem ratio_low {R : Finset ℕ} (pr : ∀ q ∈ R, 0 < q) {A B : ℕ} (hB : 0 < B)
    (low : A * (∏ q ∈ R, q) ≤ B * (∏ q ∈ R, (q+1))) : (A:ℚ)/B ≤ ∏ q ∈ R, (1 + 1/(q:ℚ)) := by
  have iden : (∏q∈R,(1+1/(q:ℚ)))*(∏q∈R,(q:ℚ))=∏q∈R,((q:ℚ)+1) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro q hq
    have pos : (0:ℚ)<q := by exact_mod_cast pr q hq
    field_simp
  have nonzero : (0:ℚ)<∏q∈R,(q:ℚ) := prod_pos (fun q hq=>by exact_mod_cast pr q hq)
  have le := (Nat.cast_le (α:=ℚ)).mpr low
  push_cast at le
  rw [← iden] at le
  rw [div_le_iff₀ (by exact_mod_cast hB)]
  nlinarith

def tA (q : ℕ) : ℚ :=
  if q = 47 then 477/460 else if q = 71 then 227529/224000 else if q = 127 then 64/63 else
  if q = 151 then 6536/6525 else if q = 191 then 477/475 else 1

def tB (q : ℕ) : ℚ := if q = 127 then 64/63 else if q = 151 then 361/360 else 1

theorem caseA {m : ℕ} {Q : Finset ℕ} (hQp : ∀ q ∈ Q, q.Prime) (hmin : ∀ q ∈ Q, 47 ≤ q) (h53 : 53 ∉ Q)
    (led : (∏q∈Q,(q+1)) ∣ 2^(m+1)*4617*(∏q∈Q,q)) (low : 113*(∏q∈Q,q) ≤ 100*(∏q∈Q,(q+1))) : False := by
  have M := master (R := Q) (K := 4617) (a := m+1) (by norm_num) (by norm_num)
    (fun q hq => ⟨hQp q hq, by have := hmin q hq; omega⟩)
    (fun q hq hd => by
      have qp := hQp q hq; have := hmin q hq
      rw [show (4617:ℕ) = 3^5*19 by norm_num] at hd
      rcases (Nat.Prime.dvd_mul qp).mp hd with h | h
      · have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow h); omega
      · have := (Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp h; omega)
    (fun q hq => by have := hmin q hq; omega) led
    (c3 := 160/159) (c19 := 87/86) (H := 383) (t := tA) (T := {47, 71, 127, 151, 191})
    (by norm_num [w]) (by norm_num [w]) (by norm_num) (by norm_num) (by norm_num)
    (fun q => by unfold tA; split_ifs <;> norm_num)
    (fun q hq => by
      simp only [mem_insert, mem_singleton, not_or] at hq
      simp [tA, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2])
    (fun q hq hsub hqH => by
      have e := smooth_form hsub
      have qp := hQp q hq
      have qlo := hmin q hq
      have q53 : q ≠ 53 := fun h => h53 (h ▸ hq)
      generalize (q+1).factorization 2 = x at e
      generalize (q+1).factorization 3 = y at e ⊢
      generalize (q+1).factorization 19 = z at e ⊢
      have bx : x < 9 := by
        by_contra hc; push_neg at hc
        have h1 : 2^9 ≤ 2^x := Nat.pow_le_pow_right (by norm_num) hc
        have h2 : 2^x ≤ q+1 := Nat.le_of_dvd (by omega) ⟨3^y*19^z, by rw [e]; ring⟩
        omega
      have by' : y < 6 := by
        by_contra hc; push_neg at hc
        have h1 : 3^6 ≤ 3^y := Nat.pow_le_pow_right (by norm_num) hc
        have h2 : 3^y ≤ q+1 := Nat.le_of_dvd (by omega) ⟨2^x*19^z, by rw [e]; ring⟩
        omega
      have bz : z < 3 := by
        by_contra hc; push_neg at hc
        have h1 : 19^3 ≤ 19^z := Nat.pow_le_pow_right (by norm_num) hc
        have h2 : 19^z ≤ q+1 := Nat.le_of_dvd (by omega) ⟨2^x*3^y, by rw [e]; ring⟩
        omega
      obtain rfl : q = 2^x*3^y*19^z - 1 := by omega
      clear hsub hq e
      interval_cases x <;> interval_cases y <;> interval_cases z <;> (revert qp qlo q53 hqH; norm_num [w, tA]))
  have L := ratio_low (fun q hq => (hQp q hq).pos) (by norm_num) low
  have hK : ∏ r ∈ (4617:ℕ).primeFactors, cost (160/159) (87/86) r ^ (4617:ℕ).factorization r =
      (160/159)^5 * (87/86) := by
    have p19 : Nat.Prime 19 := by norm_num
    rw [show (4617:ℕ) = 3^5 * 19 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), Nat.prime_three.primeFactors, p19.primeFactors,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.prime_three.factorization_pow, p19.factorization]
    rw [Finset.prod_union (by decide)]
    simp [cost]
  rw [hK] at M
  have hT : ∏ q ∈ ({47, 71, 127, 151, 191} : Finset ℕ), tA q =
      477/460 * (227529/224000) * (64/63) * (6536/6525) * (477/475) := by
    simp [tA]; norm_num
  rw [hT] at M
  have := L.trans M
  norm_num at this

theorem caseB {m : ℕ} {Q : Finset ℕ} (hQp : ∀ q ∈ Q, q.Prime) (hmin : ∀ q ∈ Q, 47 ≤ q)
    (h47 : 47 ∈ Q) (h53 : 53 ∈ Q)
    (led : (∏q∈Q,(q+1)) ∣ 2^(m+1)*4617*(∏q∈Q,q)) (low : 113*(∏q∈Q,q) ≤ 100*(∏q∈Q,(q+1)))
    (hm : 128 ≤ m) : False := by
  set R := (Q.erase 47).erase 53 with hR
  have h53' : 53 ∈ Q.erase 47 := mem_erase.mpr ⟨by norm_num, h53⟩
  have e1 : (∏q∈Q,(q+1)) = 2592 * ∏q∈R,(q+1) := by
    rw [← mul_prod_erase Q (fun q => q+1) h47, ← mul_prod_erase (Q.erase 47) (fun q => q+1) h53']; ring
  have e0 : (∏q∈Q,q) = 2491 * ∏q∈R,q := by
    rw [← mul_prod_erase Q (fun q => q) h47, ← mul_prod_erase (Q.erase 47) (fun q => q) h53']; ring
  have memR : ∀ q ∈ R, q ∈ Q ∧ q ≠ 47 ∧ q ≠ 53 := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_erase.mp hq
    obtain ⟨h3, h4⟩ := mem_erase.mp h2
    exact ⟨h4, h3, h1⟩
  have ledR : (∏q∈R,(q+1)) ∣ 2^(m-4)*141987*(∏q∈R,q) := by
    rw [e1, e0] at led
    have : 2^(m+1)*4617*(2491*∏q∈R,q) = 2592 * (2^(m-4)*141987*(∏q∈R,q)) := by
      rw [show m+1 = 5 + (m-4) by omega, pow_add]; ring
    rw [this] at led
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) led
  have lowR : 281483 * (∏q∈R,q) ≤ 259200 * (∏q∈R,(q+1)) := by
    rw [e1, e0] at low; nlinarith
  have prR : ∀ q ∈ R, q.Prime ∧ 3 < q := fun q hq => ⟨hQp q (memR q hq).1, by have := hmin q (memR q hq).1; omega⟩
  have sepR : ∀ q ∈ R, ¬ q ∣ 141987 := fun q hq hd => by
    obtain ⟨hq', n47, n53⟩ := memR q hq
    have qp := hQp q hq'; have := hmin q hq'
    rw [show (141987:ℕ) = 3*19*47*53 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul qp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul qp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul qp).mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp h; omega
        · have := (Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp h; omega
      · exact n47 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp h)
    · exact n53 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp h)
  have bud : ∀ q ∈ R, (q+1).factorization 3 ≤ 1 := by
    intro q hq
    have hb := valuationBudget (by norm_num) (fun q hq => (prR q hq).1) ledR Nat.prime_three (by norm_num)
    have n3 : (3:ℕ) ∉ R := fun h => by have := (prR 3 h).2; omega
    rw [if_neg n3] at hb
    have hk : (141987:ℕ).factorization 3 ≤ 1 := by
      by_contra hc
      have : 3^2 ∣ 141987 := (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mpr (by omega)
      norm_num at this
    have := single_le_sum (f := fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) hq
    omega
  have M := master (R := R) (K := 141987) (a := m-4) (by norm_num) (by norm_num) prR sepR
    (fun q hq => by have := hmin q (memR q hq).1; omega) ledR
    (c3 := 96/95) (c19 := 96/95) (H := 191) (t := tB) (T := {127, 151})
    (by norm_num [w]) (by norm_num [w]) (by norm_num) (by norm_num) (by norm_num)
    (fun q => by unfold tB; split_ifs <;> norm_num)
    (fun q hq => by
      simp only [mem_insert, mem_singleton, not_or] at hq
      simp [tB, hq.1, hq.2])
    (fun q hq hsub hqH => by
      have e := smooth_form hsub
      obtain ⟨hq', n47, n53⟩ := memR q hq
      have qp := hQp q hq'
      have qlo := hmin q hq'
      have hb3 := bud q hq
      generalize (q+1).factorization 2 = x at e
      generalize (q+1).factorization 3 = y at e hb3 ⊢
      generalize (q+1).factorization 19 = z at e ⊢
      have bx : x < 8 := by
        by_contra hc; push_neg at hc
        have h1 : 2^8 ≤ 2^x := Nat.pow_le_pow_right (by norm_num) hc
        have h2 : 2^x ≤ q+1 := Nat.le_of_dvd (by omega) ⟨3^y*19^z, by rw [e]; ring⟩
        omega
      have bz : z < 2 := by
        by_contra hc; push_neg at hc
        have h1 : 19^2 ≤ 19^z := Nat.pow_le_pow_right (by norm_num) hc
        have h2 : 19^z ≤ q+1 := Nat.le_of_dvd (by omega) ⟨2^x*3^y, by rw [e]; ring⟩
        omega
      obtain rfl : q = 2^x*3^y*19^z - 1 := by omega
      clear hsub hq hq' e
      interval_cases x <;> interval_cases y <;> interval_cases z <;> (revert qp qlo n47 n53 hqH; norm_num [w, tB]))
  have L := ratio_low (fun q hq => (prR q hq).1.pos) (by norm_num) lowR
  have hK : ∏ r ∈ (141987:ℕ).primeFactors, cost (96/95) (96/95) r ^ (141987:ℕ).factorization r =
      (96/95) * (96/95) * (47/46) * (53/52) := by
    have p19 : Nat.Prime 19 := by norm_num
    have p47 : Nat.Prime 47 := by norm_num
    have p53 : Nat.Prime 53 := by norm_num
    rw [show (141987:ℕ) = 3*19*47*53 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, p19.primeFactors, p47.primeFactors, p53.primeFactors,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_three.factorization, p19.factorization, p47.factorization, p53.factorization]
    rw [Finset.prod_union (by decide), Finset.prod_union (by decide), Finset.prod_union (by decide)]
    simp [cost]
    norm_num
  rw [hK] at M
  have hT : ∏ q ∈ ({127, 151} : Finset ℕ), tB q = 64/63 * (361/360) := by
    simp [tB]
  rw [hT] at M
  have := L.trans M
  norm_num at this

end OMA.P_Erdos1052_least47

open OMA.P_Erdos1052_least47 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3.H2 := by
  intro m Q hm h8 hQ E h47 hmin
  have led := ledgerE h8 E
  have low := lowerE hm E (fun q hq => (hQ q hq).1.pos)
  by_cases h53 : 53 ∈ Q
  · exact caseB (fun q hq => (hQ q hq).1) hmin h47 h53 led low hm
  · exact caseA (fun q hq => (hQ q hq).1) hmin h53 led low
