import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R1

/-!
# A spacing bound on post-crossing Collatz trajectories

Over a simple prefix the odd inputs are distinct and differ by at least two.
If all of them exceed b, the sixth power of their combined correction to the
multiplicative coefficient is at most (b+2s)/b for b positive and odd count s.
The proof uses integer products throughout. The two outstanding cases are a
finite cycle with at least 2966 odd inputs and period at least 4701, and an
injective tail obeying the estimate on every
contiguous segment. The cycle case asks for descent within a finite window.

For context on the coefficient stopping time and the multiplicative correction,
see Rozier and Terracol, https://arxiv.org/abs/2502.00948.
-/

open Finset Function

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H2_R2

private theorem one_factor {b z : ℕ} (h : b < z) :
    b * (3*z+1)^6 ≤ (b+2)*(3*z)^6 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ z from h)
  subst z
  ring_nf
  omega

/-- Pairwise distinct odd values above b incur a total sixth-power correction of
at most (b + 2s)/b for s values and b positive. -/
theorem spaced_product {ι : Type*} (S : Finset ι) (x : ι → ℕ) (b : ℕ)
    (hlo : ∀ i ∈ S, b < x i) (ho : ∀ i ∈ S, x i % 2 = 1)
    (hinj : Set.InjOn x (S : Set ι)) :
    b * (∏ i ∈ S, (3*x i+1)^6) ≤ (b+2*S.card)*(∏ i ∈ S, (3*x i)^6) := by
  classical
  induction S using Finset.induction_on_min_value x generalizing b with
  | empty => simp
  | insert a S ha hmin ih =>
    have hlt := hlo a (mem_insert_self ..)
    have hoa := ho a (mem_insert_self ..)
    have hsub : S ⊆ insert a S := subset_insert ..
    have htail (i) (hi : i ∈ S) : b+2 < x i := by
      have hm := hmin i hi
      have hne : x a ≠ x i := by
        intro e
        exact ha (hinj (mem_insert_self ..) (hsub hi) e ▸ hi)
      have hoi := ho i (hsub hi)
      omega
    have ht := ih (b+2) htail (fun i hi => ho i (hsub hi)) (hinj.mono hsub)
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    calc
      b*((3*x a+1)^6*_) = (b*(3*x a+1)^6)*(∏ i ∈ S, (3*x i+1)^6) := by ring
      _ ≤ ((b+2)*(3*x a)^6)*_ := Nat.mul_le_mul_right _ (one_factor hlt)
      _ = (3*x a)^6*((b+2)*(∏ i ∈ S, (3*x i+1)^6)) := by ring
      _ ≤ (3*x a)^6*((b+2+2*S.card)*(∏ i ∈ S, (3*x i)^6)) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

/-- Exact cross-multiplied identity for the odd-step correction. -/
theorem orbit_product (x : ℕ → ℕ)
    (step : ∀ i, 2*x (i+1) = if x i % 2 = 1 then 3*x i+1 else x i) (j : ℕ) :
    let S := (range j).filter fun i => x i % 2 = 1
    (2^j*x j)*(∏ i ∈ S, 3*x i) = (3^S.card*x 0)*(∏ i ∈ S, (3*x i+1)) := by
  dsimp only
  induction j with
  | zero => simp
  | succ j ih =>
    let S := (range j).filter fun i => x i%2=1
    change (2^j*x j)*(∏ i ∈ S, 3*x i) = (3^S.card*x 0)*(∏ i ∈ S, (3*x i+1)) at ih
    have hn : j ∉ S := fun h => (lt_irrefl _) (mem_range.mp (mem_filter.mp h).1)
    have hw := step j
    rw [range_add_one,filter_insert]
    by_cases h : x j%2 = 1
    · simp only [h, if_true] at hw ⊢
      change (2^(j+1)*x (j+1))*(∏ i ∈ insert j S,3*x i) =
        (3^(insert j S).card*x 0)*(∏ i ∈ insert j S,(3*x i+1))
      rw [card_insert_of_notMem hn,prod_insert hn,prod_insert hn,pow_succ,pow_succ,
        mul_assoc (2^j) 2,hw]
      linear_combination (3*(3*x j+1)) * ih
    · simp only [h, if_false] at hw ⊢
      rw [pow_succ, mul_assoc (2^j) 2, hw]
      exact ih

/-- Endpoint constraint independent of the locations of the odd inputs. -/
theorem prefix_bound (x : ℕ → ℕ)
    (step : ∀ i, 2*x (i+1) = if x i % 2 = 1 then 3*x i+1 else x i)
    (j b : ℕ) :
    let S := (range j).filter fun i => x i%2=1
    (∀ i ∈ S, b < x i) → Set.InjOn x (S : Set ℕ) →
    b*(2^j*x j)^6 ≤ (b+2*S.card)*(3^S.card*x 0)^6 := by
  intro S hlo hinj
  have ho (i) (h : i ∈ S) := (mem_filter.mp h).2
  have hs := spaced_product S x b hlo ho hinj
  rw [prod_pow,prod_pow] at hs
  have he := congrArg (·^6) (orbit_product x step j)
  change ((2^j*x j)*(∏ i ∈ S, 3*x i))^6 = ((3^S.card*x 0)*(∏ i ∈ S, (3*x i+1)))^6 at he
  rw [mul_pow (2^j*x j),mul_pow (3^S.card*x 0)] at he
  have hpos : 0 < (∏ i ∈ S, 3*x i)^6 := by
    apply pow_pos
    apply prod_pos
    intro i hi
    have hp : 0 < x i := lt_of_le_of_lt (Nat.zero_le _) (hlo i hi)
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    b*(2^j*x j)^6*_ = b*((2^j*x j)^6*(∏ i ∈ S,3*x i)^6) := by ring
    _ = b*((3^S.card*x 0)^6*(∏ i ∈ S,(3*x i+1))^6) := by rw [he]
    _ = (3^S.card*x 0)^6*(b*(∏ i ∈ S,(3*x i+1))^6) := by ring
    _ ≤ (3^S.card*x 0)^6*((b+2*S.card)*(∏ i ∈ S,3*x i)^6) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring


/-- The coefficient over a positive cycle is strictly below one. -/
private theorem cycle_slope (x : ℕ → ℕ)
    (step : ∀ i, 2*x (i+1) = if x i % 2 = 1 then 3*x i+1 else x i)
    {p : ℕ} (hp : 0 < p) (hz : 0 < x 0) (hcycle : x p = x 0) :
    let S := (range p).filter fun i => x i%2=1
    3^S.card < 2^p := by
  intro S
  let D := ∏ i ∈ S, 3*x i
  let N := ∏ i ∈ S, (3*x i+1)
  have hD : 0 < D := by
    apply prod_pos
    intro i hi
    have ho := (mem_filter.mp (show i ∈ (range p).filter (fun t => x t%2=1) from hi)).2
    have h : 0 < x i := by omega
    positivity
  have hDN : D ≤ N := Finset.prod_le_prod' (fun i _ => Nat.le_succ (3*x i))
  have eq := orbit_product x step p
  change (2^p*x p)*D = (3^S.card*x 0)*N at eq
  rw [hcycle] at eq
  have le : 3^S.card ≤ 2^p := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hDN).trans_eq eq.symm) hD) hz
  apply lt_of_le_of_ne le
  intro he
  have odd : Odd (3^S.card) := (by decide : Odd (3:ℕ)).pow
  have even : Even (2^p) := (by decide : Even (2:ℕ)).pow_of_ne_zero hp.ne'
  exact (Nat.not_even_iff_odd.mpr odd) (he ▸ even)



set_option maxRecDepth 16000 in
/-- A two-vector certificate for the first odd count compatible with the cycle bound. -/
theorem period_cutoff {p s n : ℕ} (hn : 860179 < n) (hslope : 3^s < 2^p)
    (hcap : (n-1)*(2^p)^6 ≤ (n-1+2*s)*(3^s)^6) : 2966 ≤ s ∧ 4701 ≤ p := by
  have low : (2:ℕ)^1054 ≤ 3^665 := by decide +kernel
  have step : 1054*s < 665*p := by
    have h : (2:ℕ)^(1054*s) < 2^(p*665) := calc
      _ = ((2:ℕ)^1054)^s := pow_mul .. 
      _ ≤ ((3:ℕ)^665)^s := Nat.pow_le_pow_left low s
      _ = ((3:ℕ)^s)^665 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 665 s]
      _ < ((2:ℕ)^p)^665 := Nat.pow_lt_pow_left hslope (by decide)
      _ = _ := (pow_mul ..).symm
    rw [Nat.mul_comm p 665] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hs : 2966 ≤ s := by
    by_contra! small
    let A := 665*p-1054*s
    let B := 2301*p-3647*s
    have hA : 0 < A := Nat.sub_pos_of_lt step
    have below : 3647*s ≤ 2301*p := by omega
    have e1 : p + 1054*B = 3647*A := by dsimp [A,B];omega
    have e2 : s + 665*B = 2301*A := by dsimp [A,B];omega
    let U : ℚ := 2^3647/3^2301
    let L : ℚ := 2^1054/3^665
    let R : ℚ := 2^p/3^s
    have hL : L ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simpa only [one_mul] using (show (2:ℚ)^1054 ≤ 3^665 by exact_mod_cast low)
    let V : ℚ := 1000891/1000000
    have hVU : V ≤ U := by
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      have hnum : (1000891:ℕ)*3^2301 ≤ 2^3647*1000000 := by decide +kernel
      exact_mod_cast hnum
    have hU : 1 ≤ U := (show (1:ℚ) ≤ V by norm_num [V]).trans hVU
    have heq : R * L^B = U^A := by
      dsimp only [R,L,U]
      rw [div_pow,div_pow,div_mul_div_comm,←pow_mul,←pow_add,←pow_mul,←pow_add,
        ←pow_mul,←pow_mul,e1,e2]
    have hR : U^A ≤ R := by
      rw [←heq]
      exact mul_le_of_le_one_right (by dsimp [R];positivity) (pow_le_one₀ (by dsimp [L];positivity) hL)
    have hcapQ : ((n-1:ℕ):ℚ) * R^6 ≤ ((n-1:ℕ):ℚ)+2*s := by
      dsimp only [R]
      rw [div_pow,←mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast hcap
    have hRpos : 0 ≤ R := by dsimp [R];positivity
    let F : ℚ := 1 + 4602/860179
    let G : ℚ := 1 + 5930/860179
    have hF : F < U^6 := (show F < V^6 by norm_num [F,V]).trans_le (pow_le_pow_left₀ (by norm_num [V]) hVU 6)
    have hG : G < (U^2)^6 := (show G < (V^2)^6 by norm_num [G,V]).trans_le
      (pow_le_pow_left₀ (by norm_num [V]) (pow_le_pow_left₀ (by norm_num [V]) hVU 2) 6)
    have hBn : (860179:ℚ) ≤ ((n-1:ℕ):ℚ) := by exact_mod_cast (show 860179 ≤ n-1 by omega)
    by_cases ha : A=1
    · have hs' : s ≤ 2301 := by omega
      have hsc : (s:ℚ) ≤ 2301 := by exact_mod_cast hs'
      rw [ha,pow_one] at hR
      have hh := hF.trans_le (pow_le_pow_left₀ (by dsimp [U];positivity) hR 6)
      have hh' := mul_lt_mul_of_pos_left hh (show (0:ℚ) < ((n-1:ℕ):ℚ) by linarith)
      dsimp only [F] at hh'
      linarith
    · have h2 : U^2 ≤ U^A := pow_le_pow_right₀ hU (by omega)
      have hsc : (s:ℚ) ≤ 2965 := by exact_mod_cast (show s ≤ 2965 by omega)
      have hh := hG.trans_le (pow_le_pow_left₀ (by dsimp [U]; positivity) (h2.trans hR) 6)
      have hh' := mul_lt_mul_of_pos_left hh (show (0:ℚ) < ((n-1:ℕ):ℚ) by linarith)
      dsimp only [G] at hh'
      linarith
  refine ⟨hs, ?_⟩
  have h : (2:ℕ)^4700 < 2^p := (show (2:ℕ)^4700 < 3^2966 by decide +kernel).trans
    ((Nat.pow_le_pow_right (by decide) hs).trans_lt hslope)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h


set_option maxRecDepth 16000 in
/-- At the lowest allowed seed the first admissible count pair actually satisfies
both numerical inequalities. This witnesses the limit of this estimate alone. -/
theorem admissible_counts :
    (3:ℕ)^2966 < 2^4701 ∧ 860179*((2:ℕ)^4701)^6 ≤ (860179+2*2966)*((3:ℕ)^2966)^6 := by
  decide +kernel

/-- Any simple positive shortcut cycle staying at or above n > 860179 has at least
2966 odd inputs and period at least 4701. The quantitative bound is retained as well. -/
theorem simple_cycle_bounds (x : ℕ → ℕ)
    (step : ∀ i, 2*x (i+1) = if x i % 2 = 1 then 3*x i+1 else x i)
    {n p : ℕ} (hn : 860179 < n) (hp : 0 < p) (ret : x p = x 0)
    (hmin : ∀ i < p, n ≤ x i) (inj : Set.InjOn x (Set.Iio p)) :
    let c := ((range p).filter fun i => x i%2=1).card
    2966 ≤ c ∧ 4701 ≤ p ∧ (n-1)*(2^p)^6 ≤ (n-1+2*c)*(3^c)^6 := by
  intro c
  have zpos : 0 < x 0 := lt_of_lt_of_le (by omega) (hmin 0 hp)
  have hb := prefix_bound x step p (n-1)
    (fun i hi => by have := hmin i (mem_range.mp (mem_filter.mp hi).1);omega)
    (inj.mono (fun _ hi => mem_range.mp (mem_filter.mp hi).1))
  change (n-1)*(2^p*x p)^6 ≤ (n-1+2*c)*(3^c*x 0)^6 at hb
  rw [ret,mul_pow (2^p) (x 0),mul_pow (3^c) (x 0),←mul_assoc,←mul_assoc] at hb
  have cut := Nat.le_of_mul_le_mul_right hb (pow_pos zpos 6)
  have hc := period_cutoff hn (cycle_slope x step hp zpos ret) cut
  exact ⟨hc.1,hc.2,cut⟩

/-- A periodic obstruction gives a finite search window and a constrained period. -/
def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n k : ℕ, 860179 < n → n % 9 = 5 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    let s := fun j : ℕ => ((range j).filter fun i => T^[i] n % 2 = 1).card
    4096 < k → 3 ^ s k < 2 ^ k → (∀ i < k, 2 ^ i ≤ 3 ^ s i) →
    n ≤ T^[k] n → 3 * (2 ^ k - 3 ^ s k) * n ≤ s k * 3 ^ s k →
    3 * (T^[k] n - n) < s k →
    let y := T^[k] n
    ∀ a p : ℕ, 0 < p →
      let z := T^[a] y
      let c := ((range p).filter fun i => T^[i] z % 2 = 1).card
      T^[p] z = z → 2966 ≤ c → 4701 ≤ p → (n-1)*(2^p)^6 ≤ (n-1+2*c)*(3^c)^6 →
      ∃ j < a+p, T^[j] y < n

/-- For an injective obstruction, each segment must pass the parity-count bound. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n k : ℕ, 860179 < n → n % 9 = 5 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    let s := fun j : ℕ => ((range j).filter fun i => T^[i] n % 2 = 1).card
    4096 < k → 3 ^ s k < 2 ^ k → (∀ i < k, 2 ^ i ≤ 3 ^ s i) →
    n ≤ T^[k] n → 3 * (2 ^ k - 3 ^ s k) * n ≤ s k * 3 ^ s k →
    3 * (T^[k] n - n) < s k →
    let y := T^[k] n
    Injective (fun i : ℕ => T^[i] y) →
    (∀ a j : ℕ,
      let z := T^[a] y
      let c := ((range j).filter fun i => T^[i] z % 2 = 1).card
      (n-1)*(2^j*n)^6 ≤ (n-1+2*c)*(3^c*z)^6) →
    ∃ j : ℕ, T^[j] y < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R1.H2 := by
  intro hcy hinf
  let T := fun v : ℕ => if v % 2 = 0 then v/2 else (3*v+1)/2
  intro n k hn h9 hres s hk hc hprior hstay hb hgap
  let y := T^[k] n
  change ∃ j : ℕ, T^[j] y < n
  by_contra! never
  have hpos : 0 < n := by omega
  have shift (a i : ℕ) : T^[i] (T^[a] y) = T^[i+a] y := (iterate_add_apply ..).symm
  have step (z i : ℕ) : 2*T^[i+1] z = if T^[i] z % 2 = 1 then 3*T^[i] z+1 else T^[i] z := by
    rw [iterate_succ_apply']
    dsimp only [T]
    split_ifs <;> omega
  have block (a j : ℕ) (hi : Set.InjOn (fun i : ℕ => T^[i] (T^[a] y))
      (Set.Iio j)) := prefix_bound (fun i => T^[i] (T^[a] y)) (step _) j (n-1)
      (fun i _ => by have h := never (i+a); rw [←shift] at h; omega)
      (hi.mono (fun i h => mem_range.mp (mem_filter.mp h).1))
  by_cases hi : Injective (fun i : ℕ => T^[i] y)
  · apply (not_exists.mpr (fun j => not_lt.mpr (never j))) (hinf n k hn h9 hres hk hc hprior hstay hb hgap hi ?_)
    intro a j
    have hseg : Injective (fun i : ℕ => T^[i] (T^[a] y)) := by
      intro i t he
      simp only [shift] at he
      have := hi he
      omega
    have hh := block a j hseg.injOn
    have he := never (j+a)
    rw [←shift] at he
    exact (Nat.mul_le_mul_left (n-1) (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^j) he) 6)).trans hh
  · have repeatPair : ∃ i t : ℕ, i<t ∧ T^[i] y = T^[t] y := by
      by_contra! h
      apply hi
      intro i t he
      rcases lt_trichotomy i t with hl | heq | hg
      · exact False.elim (h i t hl he)
      · exact heq
      · exact False.elim (h t i hg he.symm)
    obtain ⟨a,t,hat,hrep⟩ := repeatPair
    let z := T^[a] y
    have rep : IsPeriodicPt T (t-a) z := by
      change T^[t-a] (T^[a] y) = T^[a] y
      rw [shift,Nat.sub_add_cancel hat.le]
      exact hrep.symm
    let p := minimalPeriod T z
    have hp : 0<p := rep.minimalPeriod_pos (by omega)
    have hper : T^[p] z = z := isPeriodicPt_minimalPeriod T z
    have hmin (i : ℕ) (_ : i<p) : n ≤ T^[i] z := by
      change n ≤ T^[i] (T^[a] y)
      rw [shift]
      exact never _
    obtain ⟨hcmin,hpmin,ht⟩ := simple_cycle_bounds (fun i => T^[i] z) (step z) hn hp hper
      hmin (iterate_injOn_Iio_minimalPeriod (f := T) (x := z))
    obtain ⟨j,_,hj⟩ := hcy n k hn h9 hres hk hc hprior hstay hb hgap a p hp hper hcmin hpmin ht
    exact (never j).not_gt hj

/-- Recovery implies both subproblems. On a periodic tail, a witness after the
first full period can be moved back into that period. -/
theorem necessary (recover : OMA.R_Erdos1135_erdos_1135_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n k hn h9 hres s hk hc hprior hstay hb hgap y a p hp z c hper _ _ _
    let T := fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2
    obtain ⟨j,hj⟩ := recover n k hn h9 hres hk hc hprior hstay hb hgap
    change T^[j] y < n at hj
    by_cases h : j < a
    · exact ⟨j,by omega,hj⟩
    let i := j-a
    have hh : i+a = j := Nat.sub_add_cancel (by omega)
    have per : IsPeriodicPt T p z := hper
    refine ⟨i%p+a,by have := Nat.mod_lt i hp;omega,?_⟩
    change T^[i%p+a] y < n
    rw [iterate_add_apply]
    change T^[i%p] z < n
    rw [per.iterate_mod_apply]
    change T^[i] (T^[a] y) < n
    rwa [←iterate_add_apply,hh]
  · intro n k hn h9 hres s hk hc hprior hstay hb hgap y _ _
    exact recover n k hn h9 hres hk hc hprior hstay hb hgap

end OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H2_R2
