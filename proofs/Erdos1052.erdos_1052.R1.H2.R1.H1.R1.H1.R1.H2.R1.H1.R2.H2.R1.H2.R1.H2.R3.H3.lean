import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R3.H3

Least residual prime `37`. Remove `37` (`38 = 2*19` uses the whole `19`): `R = Q \ {37}` satisfies
`∏_R (q+1) ∣ 2^m * (3^5*37) * ∏_R q` and `∏_R (1+1/q) ≥ 1.13 * 37/38`.
Valuation pricing (`dual`, copied with the other generic lemmas from the sibling proof of `R3.H2`, which credits
the merged reductions they come from) with *individual* prices: `c 3 = 101/100` and special prices for
`37, 47, 53, 71, 73, 127`, default `r/(r-1)` otherwise. A prime `q ∉ {47,53,71,73,127}` of `R` with a special
factor `f ∣ q+1` is at least an explicit threshold `L f` (the least admissible `q ≡ -1 mod f` outside the
list: `443, 281, 211, 283, 7883, 761`), checked by `decide` over `k` with `q = f*k-1`: each candidate is
composite or `q+1` has a factor that is excluded from `Q`. The priced bound is `< 1.13 * 37/38`.
-/

namespace OMA.P_Erdos1052_least37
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

open Classical in
/-- The slack: the table value, times the weight for a Mersenne prime past the threshold. -/
noncomputable def slack (H : ℕ) (t : ℕ → ℚ) (q : ℕ) : ℚ :=
  t q * (if (∃ j : ℕ, q + 1 = 2 ^ j) ∧ H ≤ q then w q else 1)

theorem w_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ w q := by
  unfold w
  have : (2:ℚ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]; linarith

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


/- ## Individual prices for the least-prime-37 case -/

/-- Odd primes that cannot divide `q + 1` for `q ∈ Q \ {37}` (they are neither in `Q` nor in `3^5*37`). -/
def Bad : List ℕ := [5,7,11,13,17,19,23,29,31,43,67,83,257,331,661]
def Ds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
def SpL : List ℕ := [47,53,71,73,127]

def good (f L k : ℕ) : Bool :=
  decide (f*k-1 < 41) || decide (L ≤ f*k-1) || SpL.contains (f*k-1) ||
  Ds.any (fun d => (f*k-1) % d == 0 && decide (d < f*k-1)) || Bad.any (fun b => (f*k) % b == 0)

theorem Ds_two : ∀ d ∈ Ds, 2 ≤ d := by decide

theorem Bad_prime : ∀ b ∈ Bad, b.Prime := by
  intro b hb
  simp only [Bad, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem Bad_out : ∀ b ∈ Bad, b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 37 ∧
    (b < 41 ∨ b ∈ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) := by decide

theorem threshold {f L : ℕ} (hf : 0 < f) (chk : (List.range' 1 (L/f+1)).all (good f L) = true)
    {q : ℕ} (qp : q.Prime) (q41 : 41 ≤ q) (qS : q ∉ SpL) (nb : ∀ b ∈ Bad, ¬ b ∣ q+1)
    (fd : f ∣ q+1) : L ≤ q := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hk⟩ := fd
  have k1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have kL : k < 1 + (L/f+1) := by
    have h1 : f*k ≤ L := by omega
    have : k ≤ L/f := (Nat.le_div_iff_mul_le hf).mpr (by rw [mul_comm]; exact h1)
    omega
  have g := List.all_eq_true.mp chk k (List.mem_range'_1.mpr ⟨k1, kL⟩)
  have hq : f*k-1 = q := by omega
  simp only [good, hq, Bool.or_eq_true, decide_eq_true_eq] at g
  rcases g with (((h|h)|h)|h)|h
  · omega
  · omega
  · exact qS (by simpa using h)
  · obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have d2 := Ds_two d hd
    rcases qp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.1) with h' | h' <;> omega
  · obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    simp only [beq_iff_eq] at h
    exact nb b hb (by rw [hk]; exact Nat.dvd_of_mod_eq_zero h)

def cost (r : ℕ) : ℚ :=
  if r = 3 then 101/100 else if r = 37 then 3996/3941 else if r = 47 then 141/140 else
  if r = 53 then 106/105 else if r = 71 then 142/141 else if r = 73 then 3942/3941 else
  if r = 127 then 381/380 else if 2 ≤ r then (r:ℚ)/((r:ℚ)-1) else 1

def tt (q : ℕ) : ℚ :=
  if q = 47 then 720/707 else if q = 71 then 480000/479447 else if q = 127 then 96/95 else
  if q = 191 then 1920/1919 else 1

theorem cost_one (r : ℕ) : 1 ≤ cost r := by
  unfold cost
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> try norm_num
  have : (2:ℚ) ≤ r := by exact_mod_cast h8
  rw [le_div_iff₀ (by linarith)]; linarith

theorem tt_one (q : ℕ) : 1 ≤ tt q := by unfold tt; split_ifs <;> norm_num

theorem cost_def {r : ℕ} (h3 : r ≠ 3) (h37 : r ≠ 37) (h47 : r ≠ 47) (h53 : r ≠ 53) (h71 : r ≠ 71)
    (h73 : r ≠ 73) (h127 : r ≠ 127) (h2 : 2 ≤ r) : cost r = (r:ℚ)/((r:ℚ)-1) := by
  unfold cost
  rw [if_neg h3, if_neg h37, if_neg h47, if_neg h53, if_neg h71, if_neg h73, if_neg h127, if_pos h2]

theorem prodLB {q f e : ℕ} (hf : f ∈ (q+1).primeFactors.erase 2) (he : e ≤ (q+1).factorization f) :
    cost f ^ e ≤ ∏ g ∈ (q+1).primeFactors.erase 2, cost g ^ (q+1).factorization g :=
  (pow_le_pow_right₀ (cost_one f) he).trans
    (single_le (g := fun g => cost g ^ (q+1).factorization g) (fun g _ => one_le_pow₀ (cost_one g)) hf)

theorem mem_pf {q f : ℕ} (fp : f.Prime) (f2 : f ≠ 2) (fd : f ∣ q+1) : f ∈ (q+1).primeFactors.erase 2 :=
  mem_erase.mpr ⟨f2, Nat.mem_primeFactors.mpr ⟨fp, fd, Nat.succ_ne_zero q⟩⟩

theorem fact_ge {n f e : ℕ} (fp : f.Prime) (hn : n ≠ 0) (h : f^e ∣ n) : e ≤ n.factorization f :=
  (fp.pow_dvd_iff_le_factorization hn).mp h

theorem three_LB (q : ℕ) :
    cost 3 ^ (q+1).factorization 3 ≤ ∏ g ∈ (q+1).primeFactors.erase 2, cost g ^ (q+1).factorization g := by
  by_cases y0 : (q+1).factorization 3 = 0
  · rw [y0, pow_zero]; exact one_le_prod (fun f _ => one_le_pow₀ (cost_one f))
  · exact prodLB (mem_pf Nat.prime_three (by norm_num)
      (Nat.dvd_of_factorization_pos y0)) le_rfl

/-- The special primes pay with their explicit factors. -/
theorem pay_special {q : ℕ} (hS : q ∈ SpL) :
    (1 + 1/(q:ℚ)) * cost q ≤ slack 383 tt q * ∏ f ∈ (q+1).primeFactors.erase 2, cost f ^ (q+1).factorization f := by
  have p37 : Nat.Prime 37 := by norm_num
  simp only [SpL, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl|rfl|rfl|rfl|rfl
  · have hs : slack 383 tt 47 = 720/707 := by simp [slack, tt]
    have := prodLB (q:=47) (f:=3) (e:=1) (mem_pf Nat.prime_three (by norm_num) (by norm_num))
      (fact_ge Nat.prime_three (by norm_num) (by norm_num))
    rw [hs]
    calc (1+1/((47:ℕ):ℚ))*cost 47 = 720/707 * cost 3 ^ 1 := by norm_num [cost]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by norm_num)
  · have hs : slack 383 tt 53 = 1 := by simp [slack, tt]
    have := prodLB (q:=53) (f:=3) (e:=3) (mem_pf Nat.prime_three (by norm_num) (by norm_num))
      (fact_ge Nat.prime_three (by norm_num) (by norm_num))
    rw [hs, one_mul]
    calc (1+1/((53:ℕ):ℚ))*cost 53 ≤ cost 3 ^ 3 := by norm_num [cost]
      _ ≤ _ := this
  · have hs : slack 383 tt 71 = 480000/479447 := by simp [slack, tt]
    have := prodLB (q:=71) (f:=3) (e:=2) (mem_pf Nat.prime_three (by norm_num) (by norm_num))
      (fact_ge Nat.prime_three (by norm_num) (by norm_num))
    rw [hs]
    calc (1+1/((71:ℕ):ℚ))*cost 71 ≤ 480000/479447 * cost 3 ^ 2 := by norm_num [cost]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by norm_num)
  · have hs : slack 383 tt 73 = 1 := by simp [slack, tt]
    have := prodLB (q:=73) (f:=37) (e:=1) (mem_pf p37 (by norm_num) (by norm_num))
      (fact_ge p37 (by norm_num) (by norm_num))
    rw [hs, one_mul]
    calc (1+1/((73:ℕ):ℚ))*cost 73 ≤ cost 37 ^ 1 := by norm_num [cost]
      _ ≤ _ := this
  · have hs : slack 383 tt 127 = 96/95 := by simp [slack, tt]
    rw [hs]
    calc (1+1/((127:ℕ):ℚ))*cost 127 ≤ 96/95 * 1 := by norm_num [cost]
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_prod (fun f _ => one_le_pow₀ (cost_one f))) (by norm_num)

/-- `w q ≤ c f` for a special factor `f` of `q + 1`, by the thresholds. -/
theorem special_child {q f : ℕ} (qp : q.Prime) (q41 : 41 ≤ q) (qS : q ∉ SpL) (nb : ∀ b ∈ Bad, ¬ b ∣ q+1)
    (fd : f ∣ q+1) (hf : f = 37 ∨ f = 47 ∨ f = 53 ∨ f = 71 ∨ f = 73 ∨ f = 127) : w q ≤ cost f := by
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · have := threshold (f:=37) (L:=443) (by norm_num) (by decide) qp q41 qS nb fd
    exact (B_anti (by norm_num) this).trans (by norm_num [cost])
  · have := threshold (f:=47) (L:=281) (by norm_num) (by decide) qp q41 qS nb fd
    exact (B_anti (by norm_num) this).trans (by norm_num [cost])
  · have := threshold (f:=53) (L:=211) (by norm_num) (by decide) qp q41 qS nb fd
    exact (B_anti (by norm_num) this).trans (by norm_num [cost])
  · have := threshold (f:=71) (L:=283) (by norm_num) (by decide) qp q41 qS nb fd
    exact (B_anti (by norm_num) this).trans (by norm_num [cost])
  · have := threshold (f:=73) (L:=7883) (by norm_num) (by decide) qp q41 qS nb fd
    exact (B_anti (by norm_num) this).trans (by norm_num [cost])
  · have := threshold (f:=127) (L:=761) (by norm_num) (by decide) qp q41 qS nb fd
    exact (B_anti (by norm_num) this).trans (by norm_num [cost])

/-- A `q` with `q + 1 = 2^x 3^y` below `383`, outside the special list. -/
theorem smooth_small {q x y : ℕ} (qp : q.Prime) (q41 : 41 ≤ q) (qS : q ∉ SpL) (hqH : q < 383)
    (e : q + 1 = 2^x * 3^y) : w q ≤ tt q * (101/100)^y := by
  have bx : x < 9 := by
    by_contra hc; push_neg at hc
    have h1 : 2^9 ≤ 2^x := Nat.pow_le_pow_right (by norm_num) hc
    have h2 : 2^x ≤ q+1 := Nat.le_of_dvd (by omega) ⟨3^y, by rw [e]⟩
    omega
  have by' : y < 6 := by
    by_contra hc; push_neg at hc
    have h1 : 3^6 ≤ 3^y := Nat.pow_le_pow_right (by norm_num) hc
    have h2 : 3^y ≤ q+1 := Nat.le_of_dvd (by omega) ⟨2^x, by rw [e]; ring⟩
    omega
  obtain rfl : q = 2^x*3^y - 1 := by omega
  clear e
  interval_cases x <;> interval_cases y <;> (revert qp q41 qS hqH; norm_num [w, tt, SpL])

theorem pay {q : ℕ} (qp : q.Prime) (q41 : 41 ≤ q) (nb : ∀ b ∈ Bad, ¬ b ∣ q+1) :
    (1 + 1/(q:ℚ)) * cost q ≤ slack 383 tt q * ∏ f ∈ (q+1).primeFactors.erase 2, cost f ^ (q+1).factorization f := by
  by_cases hS : q ∈ SpL
  · exact pay_special hS
  have Gone : 1 ≤ ∏ f ∈ (q+1).primeFactors.erase 2, cost f ^ (q+1).factorization f :=
    one_le_prod (fun f _ => one_le_pow₀ (cost_one f))
  have wq1 := w_ge_one (show 2 ≤ q by omega)
  have sone : 1 ≤ slack 383 tt q := by
    unfold slack; split_ifs
    · exact one_le_mul_of_one_le_of_one_le (tt_one q) wq1
    · rw [mul_one]; exact tt_one q
  have hS' : q ≠ 47 ∧ q ≠ 53 ∧ q ≠ 71 ∧ q ≠ 73 ∧ q ≠ 127 := by
    simp only [SpL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS; exact hS
  have hcq : cost q = (q:ℚ)/((q:ℚ)-1) :=
    cost_def (by omega) (by omega) hS'.1 hS'.2.1 hS'.2.2.1 hS'.2.2.2.1 hS'.2.2.2.2 (by omega)
  have qq : (41:ℚ) ≤ q := by exact_mod_cast q41
  have lhs : (1 + 1/(q:ℚ)) * cost q = w q := by
    rw [hcq]; unfold w; field_simp
  rw [lhs]
  by_cases hex : ∃ f ∈ (q+1).primeFactors.erase 2, f ≠ 3
  · obtain ⟨f, hf, hf3⟩ := hex
    obtain ⟨odd, mem⟩ := mem_erase.mp hf
    obtain ⟨fp, dv, _⟩ := Nat.mem_primeFactors.mp mem
    have key : w q ≤ cost f := by
      by_cases hfs : f = 37 ∨ f = 47 ∨ f = 53 ∨ f = 71 ∨ f = 73 ∨ f = 127
      · exact special_child qp q41 hS nb dv hfs
      · simp only [not_or] at hfs
        have b2 := two_mul_le fp odd qp (by omega) dv
        have f2 := fp.two_le
        have h1 := B_anti (by omega : 2 ≤ 2*f-1) (by omega : 2*f-1 ≤ q)
        have hcf := cost_def hf3 hfs.1 hfs.2.1 hfs.2.2.1 hfs.2.2.2.1 hfs.2.2.2.2.1 hfs.2.2.2.2.2 f2
        have hwf : ((((2*f-1 : ℕ) : ℚ)) + 1)/(((2*f-1 : ℕ) : ℚ) - 1) = (f:ℚ)/((f:ℚ)-1) := by
          have ff : (2:ℚ) ≤ f := by exact_mod_cast f2
          rw [Nat.cast_sub (by omega)]; push_cast
          rw [div_eq_div_iff (by linarith) (by linarith)]; ring
        rw [hcf]; unfold w; rw [← hwf]; exact h1
    have pos : 1 ≤ (q+1).factorization f := fp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    calc w q ≤ cost f ^ 1 := by rw [pow_one]; exact key
      _ ≤ _ := prodLB hf pos
      _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans Gone) sone
  · push_neg at hex
    have e := smooth_form (fun f hf => Or.inl (hex f hf))
    have z0 : (q+1).factorization 19 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (nb 19 (by decide))
    rw [z0, pow_zero, mul_one] at e
    have T3 := three_LB q
    by_cases hqH : q < 383
    · have hs : slack 383 tt q = tt q := by
        unfold slack; rw [if_neg (by omega), mul_one]
      rw [hs]
      have := smooth_small qp q41 hS hqH e
      calc w q ≤ tt q * cost 3 ^ (q+1).factorization 3 := by simpa [cost] using this
        _ ≤ _ := mul_le_mul_of_nonneg_left T3 (zero_le_one.trans (tt_one q))
    · push_neg at hqH
      by_cases y0 : (q+1).factorization 3 = 0
      · have hm : ∃ j : ℕ, q + 1 = 2 ^ j := ⟨(q+1).factorization 2, by rw [y0] at e; simpa using e⟩
        have hs : slack 383 tt q = tt q * w q := by
          unfold slack; rw [if_pos ⟨hm, hqH⟩]
        rw [hs]
        calc w q ≤ tt q * w q := le_mul_of_one_le_left (zero_le_one.trans wq1) (tt_one q)
          _ ≤ _ := le_mul_of_one_le_right (by nlinarith [tt_one q]) Gone
      · have wH := B_anti (by norm_num) hqH
        change w q ≤ w 383 at wH
        calc w q ≤ cost 3 ^ 1 := wH.trans (by norm_num [w, cost])
          _ ≤ cost 3 ^ (q+1).factorization 3 := pow_le_pow_right₀ (cost_one 3) (by omega)
          _ ≤ _ := T3
          _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans Gone) sone

end OMA.P_Erdos1052_least37

open Finset OMA.P_Erdos1052_least37 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3.H3 := by
  intro m Q hm h8 hQ E h37 hmin
  have led := ledgerE h8 E
  have low := lowerE hm E (fun q hq => (hQ q hq).1.pos)
  set R := Q.erase 37 with hRdef
  have e1 : (∏q∈Q,(q+1)) = 38 * ∏q∈R,(q+1) := (mul_prod_erase Q (fun q => q+1) h37).symm
  have e0 : (∏q∈Q,q) = 37 * ∏q∈R,q := (mul_prod_erase Q (fun q => q) h37).symm
  have ledR : (∏q∈R,(q+1)) ∣ 2^m*8991*(∏q∈R,q) := by
    rw [e1, e0] at led
    have : 2^(m+1)*4617*(37*∏q∈R,q) = 38 * (2^m*8991*(∏q∈R,q)) := by rw [pow_succ]; ring
    rw [this] at led
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) led
  have lowR : 4181 * (∏q∈R,q) ≤ 3800 * (∏q∈R,(q+1)) := by
    rw [e1, e0] at low; linarith
  have memR : ∀ q ∈ R, q ∈ Q ∧ q ≠ 37 := fun q hq => ⟨mem_of_mem_erase hq, ne_of_mem_erase hq⟩
  have hR : ∀ q ∈ R, q.Prime ∧ 41 ≤ q := by
    intro q hq
    obtain ⟨hq', n37⟩ := memR q hq
    have qp := (hQ q hq').1
    refine ⟨qp, ?_⟩
    by_contra hc
    have := hmin q hq'
    interval_cases q <;> first | (norm_num at qp; done) | exact n37 rfl
  have exR : ∀ q ∈ R, q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) :=
    fun q hq => (hQ q (memR q hq).1).2.2.2
  have clos : ∀ q ∈ R, ∀ f : ℕ, f.Prime → f ∣ q+1 → f ≠ 2 → f ∈ R ∨ f = 3 ∨ f = 37 := by
    intro q hq f fp fd f2
    have h1 : f ∣ 2^m*8991*(∏q∈R,q) := (fd.trans (dvd_prod_of_mem (fun q => q+1) hq)).trans ledR
    rcases (Nat.Prime.dvd_mul fp).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul fp).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq fp Nat.prime_two).mp (fp.dvd_of_dvd_pow h)) f2
      · rw [show (8991:ℕ) = 3^5*37 by norm_num] at h
        rcases (Nat.Prime.dvd_mul fp).mp h with h | h
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq fp Nat.prime_three).mp (fp.dvd_of_dvd_pow h)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq fp (by norm_num)).mp h))
    · obtain ⟨q', hq', hd⟩ := (Prime.dvd_finsetProd_iff fp.prime _).mp h
      left; rwa [(Nat.prime_dvd_prime_iff_eq fp (hR q' hq').1).mp hd]
  have nb : ∀ q ∈ R, ∀ b ∈ Bad, ¬ b ∣ q+1 := by
    intro q hq b hb hd
    obtain ⟨b2, b3, b37, bo⟩ := Bad_out b hb
    rcases clos q hq b (Bad_prime b hb) hd b2 with h | h | h
    · rcases bo with h' | h'
      · have := (hR b h).2; omega
      · exact exR b h h'
    · exact b3 h
    · exact b37 h
  have sep : ∀ p ∈ R, ¬ p ∣ 8991 := by
    intro p hp hd
    obtain ⟨qp, q41⟩ := hR p hp
    have n37 := (memR p hp).2
    rw [show (8991:ℕ) = 3^5*37 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul qp).mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow h); omega
    · exact n37 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp h)
  have D := dual (R := R) (K := 8991) (a := m) (by norm_num) (by norm_num)
    (fun p hp => ⟨(hR p hp).1, by have := (hR p hp).2; omega⟩) sep ledR cost (slack 383 tt) cost_one
    (fun p hp => by
      unfold slack; split_ifs
      · exact mul_nonneg (zero_le_one.trans (tt_one p)) (zero_le_one.trans (w_ge_one (hR p hp).1.two_le))
      · exact mul_nonneg (zero_le_one.trans (tt_one p)) zero_le_one)
    (fun p hp => pay (hR p hp).1 (hR p hp).2 (nb p hp))
  have SP := slack_prod (R := R) (H := 383) (t := tt) (T := {47, 71, 127, 191}) (fun q hq => (hR q hq).1)
    (by norm_num) tt_one (fun q hq => by
      simp only [mem_insert, mem_singleton, not_or] at hq
      simp [tt, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2])
  have hK : ∏ r ∈ (8991:ℕ).primeFactors, cost r ^ (8991:ℕ).factorization r = (101/100)^5 * (3996/3941) := by
    have p37 : Nat.Prime 37 := by norm_num
    rw [show (8991:ℕ) = 3^5 * 37 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), Nat.prime_three.primeFactors, p37.primeFactors,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.prime_three.factorization_pow, p37.factorization]
    rw [Finset.prod_union (by decide)]
    simp [cost]
  have hT : ∏ q ∈ ({47, 71, 127, 191} : Finset ℕ), tt q = 720/707 * (480000/479447) * (96/95) * (1920/1919) := by
    simp [tt]; norm_num
  rw [hK] at D
  rw [hT] at SP
  have L := ratio_low (fun q hq => (hR q hq).1.pos) (by norm_num) lowR
  have Kpos : (0:ℚ) ≤ (101/100)^5 * (3996/3941) := by norm_num
  have := L.trans (D.trans (mul_le_mul_of_nonneg_right SP Kpos))
  norm_num at this
