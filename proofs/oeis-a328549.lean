import OMAStatements.S_oeis_a328549

namespace FourRecords

inductive Kind | superior | colossal | miserable deriving DecidableEq, Repr

def model : Kind → ℚ → ℚ → ℚ → ℚ
  | .superior,t,_,x => t^14/x^3
  | .colossal,_,v,x => v^96/x
  | .miserable,t,v,x => (t/v)^5/x

private theorem model_mul (k : Kind) (t v x T V X : ℚ) :
    model k (t*T) (v*V) (x*X) = model k t v x * model k T V X := by
  cases k <;> simp [model,div_eq_mul_inv,mul_pow,mul_inv_rev] <;> ring

def geom (p a : ℕ) : ℕ := ∑ j ∈ Finset.range (a+1), p^j

private theorem geom_succ (p a : ℕ) : geom p (a+1) = p*geom p a + 1 := by
  unfold geom
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero,pow_succ']
private theorem geom_ge (p a : ℕ) : p^a ≤ geom p a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self a))

def localScore (k : Kind) (p a : ℕ) : ℚ :=
  model k (a+1) ((geom p a : ℚ)/(p:ℚ)^a) ((p:ℚ)^a)

def expo (p : ℕ) : ℕ :=
  if p=2 then 6 else if p=3 then 3 else if p=5 then 2
  else if p∈([7,11,13,17,19,23] : List ℕ) then 1 else 0

private theorem local_nonneg (k : Kind) (p a : ℕ) : 0 ≤ localScore k p a := by
  cases k <;> simp only [localScore,model] <;> positivity

private theorem changeScore (k : Kind) (p a : ℕ) (hp : 2 ≤ p) :
    localScore k p (a+1) = localScore k p a *
      model k (((a:ℚ)+2)/(a+1)) (1+1/((p:ℚ)*geom p a)) p := by
  have pp : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
  have gg : (0:ℚ)<geom p a := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (by omega : 0<p) a) (geom_ge p a)
  unfold localScore
  rw [← model_mul]
  congr 1
  · push_cast
    field_simp
    ring
  · rw [geom_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,pow_succ]
    field_simp
  · exact pow_succ ..

private theorem dec_step (k : Kind) (p a : ℕ) (hp : 2 ≤ p) (h : 32 ≤ p ∨ 8 ≤ a) :
    localScore k p (a+1) ≤ localScore k p a := by
  have pp : (2:ℚ)≤p := by exact_mod_cast hp
  have pg : 1 ≤ geom p a := (Nat.one_le_pow _ _ (by omega)).trans (geom_ge p a)
  have gq : (1:ℚ)≤geom p a := by exact_mod_cast pg
  let u : ℚ := ((a:ℚ)+2)/(a+1)
  let v : ℚ := 1+1/((p:ℚ)*geom p a)
  have up : 0≤u := by dsimp [u]; positivity
  have vp : 1≤v := by
    dsimp [v]
    exact le_add_of_nonneg_right (by positivity)
  have uv : u/v ≤ u := div_le_self up vp
  have help (U V P : ℚ) (hu : u≤U) (hv : v≤V) (hP : P≤p)
      (h1 : U^14 ≤ P^3) (h2 : V^96 ≤ P) (h3 : U^5 ≤ P) (h0 : 0≤P) :
      model k u v p ≤ 1 := by
    cases k with
    | superior =>
      apply (div_le_one (by positivity : (0:ℚ)<(p:ℚ)^3)).mpr
      exact (pow_le_pow_left₀ up hu 14).trans (h1.trans (pow_le_pow_left₀ h0 hP 3))
    | colossal =>
      apply (div_le_one (by positivity : (0:ℚ)<p)).mpr
      exact (pow_le_pow_left₀ (by linarith) hv 96).trans (h2.trans hP)
    | miserable =>
      apply (div_le_one (by positivity : (0:ℚ)<p)).mpr
      exact (pow_le_pow_left₀ (by positivity) (uv.trans hu) 5).trans (h3.trans hP)
  have hr : model k u v p ≤ 1 := by
    rcases h with h | h
    · have hq : (32:ℚ) ≤ p := by exact_mod_cast h
      apply help 2 (33/32) 32 _ _ hq <;> try norm_num
      · dsimp [u]; apply (div_le_iff₀ (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℚ) a]
      · dsimp [v]; have hx : (32:ℚ)≤p*geom p a := by nlinarith
        have hz : 1/((p:ℚ)*geom p a) ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) hx
        linarith
    · have aq : (8:ℚ) ≤ a := by exact_mod_cast h
      have hbig : 256 ≤ geom p a := calc
        256 = 2^8 := by decide
        _ ≤ p^8 := Nat.pow_le_pow_left hp _
        _ ≤ p^a := Nat.pow_le_pow_right (by omega) h
        _ ≤ _ := geom_ge p a
      apply help (10/9) (513/512) 2 _ _ pp <;> try norm_num
      · dsimp [u]; apply (div_le_iff₀ (by positivity)).mpr; linarith
      · dsimp [v]; have gx : (256:ℚ) ≤ geom p a := by exact_mod_cast hbig
        have hx : (512:ℚ)≤p*geom p a := by nlinarith
        have hz : 1/((p:ℚ)*geom p a) ≤ 1/512 := one_div_le_one_div_of_le (by norm_num) hx
        linarith
  rw [changeScore k p a hp]
  exact mul_le_of_le_one_right (local_nonneg ..) hr

private theorem small_table (k : Kind) :
    ∀ p : Fin 32, p.val.Prime → ∀ a : Fin 9,
      localScore k p.val a.val ≤ localScore k p.val (expo p.val) := by
  cases k <;> decide +kernel

theorem local_max (k : Kind) (p a : ℕ) (hp : p.Prime) :
    localScore k p a ≤ localScore k p (expo p) := by
  by_cases h : p < 32
  · have low (a : ℕ) (ha : a≤8) := small_table k ⟨p,h⟩ hp ⟨a,by omega⟩
    by_cases ha : a ≤ 8
    · exact low a ha
    · have mono : Antitone (fun j => localScore k p (8+j)) := antitone_nat_of_succ_le (fun j =>
          dec_step k p (8+j) hp.two_le (Or.inr (by omega)))
      have hm := mono (Nat.zero_le (a-8))
      change localScore k p (8+(a-8)) ≤ localScore k p 8 at hm
      rw [show 8+(a-8)=a by omega] at hm
      exact hm.trans (low 8 le_rfl)
  · have he : expo p = 0 := by
      simp only [expo,List.mem_cons,List.not_mem_nil,or_false]
      split_ifs <;> omega
    rw [he]
    exact (antitone_nat_of_succ_le (fun j => dec_step k p j hp.two_le (Or.inl (by omega)))) (Nat.zero_le a)

end FourRecords
namespace FourRecords

def score (k : Kind) (n : ℕ) : ℚ :=
  model k n.divisors.card ((∑ d ∈ n.divisors, d : ℕ) / (n : ℚ)) n

private theorem score_mul (k : Kind) (x y : ℕ) (hc : x.Coprime y) :
    score k (x*y) = score k x * score k y := by
  unfold score
  rw [hc.card_divisors_mul,hc.sum_divisors_mul]
  push_cast
  rw [← model_mul]
  congr 1
  ring

private theorem score_pp (k : Kind) (p a : ℕ) (hp : p.Prime) :
    score k (p^a) = localScore k p a := by
  have ht := ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
  have hs := ArithmeticFunction.sigma_one_apply_prime_pow (i:=a) hp
  rw [ArithmeticFunction.sigma_zero_apply] at ht
  rw [ArithmeticFunction.sigma_one_apply] at hs
  simp [score, localScore, geom, ht, hs]

private theorem factN (p : ℕ) : (321253732800:ℕ).factorization p = expo p := by
  rw [← Nat.primeFactorsList_count_eq]
  have h : (321253732800:ℕ).primeFactorsList =
      [2,2,2,2,2,2,3,3,3,5,5,7,11,13,17,19,23] := by decide +kernel
  rw [h]
  by_cases hp : p < 32
  · have ht : ∀ j : Fin 32, ([2,2,2,2,2,2,3,3,3,5,5,7,11,13,17,19,23] : List ℕ).count j.val = expo j.val := by decide +kernel
    exact ht ⟨p,hp⟩
  · have he : expo p = 0 := by
      simp only [expo,List.mem_cons,List.not_mem_nil,or_false]
      split_ifs <;> omega
    rw [he,List.count_eq_zero]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem score_prod (k : Kind) (n : ℕ) (hn : n ≠ 0) (s : Finset ℕ)
    (hs : n.primeFactors ⊆ s) :
    score k n = ∏ p ∈ s, localScore k p (n.factorization p) := by
  have one : score k 1 = 1 := by cases k <;> simp [score,model]
  rw [Nat.multiplicative_factorization (score k) (score_mul k) one hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  calc _ = ∏ p ∈ n.primeFactors, localScore k p (n.factorization p) := by
             apply Finset.prod_congr rfl
             exact fun p hp => score_pp k p _ (Nat.prime_of_mem_primeFactors hp)
       _ = _ := by
             apply Finset.prod_subset hs
             intro p _ hp
             have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
             cases k <;> simp [he,localScore,geom,model]

theorem score_max (k : Kind) (m : ℕ) (hm : 0 < m) :
    score k m ≤ score k 321253732800 := by
  let n : ℕ := 321253732800
  let s := m.primeFactors ∪ n.primeFactors
  change score k m ≤ score k n
  rw [score_prod k m hm.ne' s Finset.subset_union_left,
    score_prod k n (by decide) s Finset.subset_union_right]
  apply Finset.prod_le_prod (fun _ _ => local_nonneg ..)
  intro p hp
  have hp' : p.Prime := (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  rw [show n.factorization p = expo p from factN p]
  exact local_max k p _ hp'

end FourRecords

namespace FourRecords
open OMA.S_oeis_a328549 Filter
open scoped Topology

abbrev N : ℕ := 321253732800

-- The least divisor on just one side controls the sign at negative infinity.
-- Compare minimumnz's opposite-direction obstruction in oeis-a095849.R1.
private theorem eventually_wins {m n d : ℕ}
    (hd : d ∈ n.divisors \ m.divisors)
    (hf : ∀ c ∈ m.divisors \ n.divisors, d<c) :
    ∀ᶠ k : ℝ in atBot, divisorPowerSum m k < divisorPowerSum n k := by
  classical
  let u := m.divisors \ n.divisors
  let v := n.divisors \ m.divisors
  have dp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1
  have lim : Tendsto (fun k : ℝ => ∑ c ∈ u, ((c:ℝ)/d)^k) atBot (𝓝 0) := by
    simpa using tendsto_finsetSum u (fun c hc => tendsto_rpow_atBot_of_base_gt_one
      ((c:ℝ)/d) ((one_lt_div dp).mpr (by exact_mod_cast hf c hc)))
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hk
  have he (c : ℕ) : (c:ℝ)^k / (d:ℝ)^k = ((c:ℝ)/d)^k := (Real.div_rpow (by positivity) dp.le _).symm
  have hsmall : (∑ c ∈ u, (c:ℝ)^k) < (d:ℝ)^k := by
    apply (div_lt_one (Real.rpow_pos_of_pos dp _)).mp
    rwa [Finset.sum_div, Finset.sum_congr rfl (fun c _ => he c)]
  have hlarge : (d:ℝ)^k ≤ ∑ c ∈ v, (c:ℝ)^k :=
    Finset.single_le_sum (fun c _ => Real.rpow_nonneg (by positivity) _) hd
  change (∑ c ∈ m.divisors,(c:ℝ)^k) < ∑ c ∈ n.divisors,(c:ℝ)^k
  rw [← Finset.sum_inter_add_sum_sdiff m.divisors n.divisors (fun c : ℕ => (c:ℝ)^k),
    ← Finset.sum_inter_add_sum_sdiff n.divisors m.divisors (fun c : ℕ => (c:ℝ)^k),
    Finset.inter_comm n.divisors m.divisors]
  exact add_lt_add_right (hsmall.trans_le hlarge) _

private def divisorPrefix (d : ℕ) : ℕ := ((Finset.range d).filter (fun j => j ∣ N)).lcm id

private theorem pref_dvd {d m : ℕ} (h : ∀ j < d, j ∣ N → j ∣ m) : divisorPrefix d ∣ m := by
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact h j (Finset.mem_range.mp hj) hj'

private theorem witness {m : ℕ} (hm : 0 < m) (hlt : m < N) :
    ∃ d ∈ N.divisors \ m.divisors, ∀ c ∈ m.divisors \ N.divisors, d<c := by
  classical
  have tab : ∀ j : Fin 65, 0 < j.val → ¬ j.val ∣ N → N ≤ Nat.lcm (divisorPrefix j.val) j.val := by decide +kernel
  have full : divisorPrefix 65 = N := by decide +kernel
  have diff : ∃ j, j < 65 ∧ ¬ (j ∣ N ↔ j ∣ m) := by
    by_contra! hh
    have hdiv := pref_dvd (d:=65) (m:=m) (fun j hj => (hh j hj).mp)
    rw [full] at hdiv
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hm hdiv)
  let d := Nat.find diff
  have df : d < 65 ∧ ¬ (d ∣ N ↔ d ∣ m) := Nat.find_spec diff
  obtain ⟨dl,hd⟩ := df
  have prev (j : ℕ) (h : j < d) : j ∣ N ↔ j ∣ m := by
    by_contra hn
    exact Nat.find_min diff h ⟨h.trans dl,hn⟩
  have dn : d ∣ N := by
    by_contra hh
    have dm : d ∣ m := by
      by_contra hdm
      exact hd ⟨fun h => (hh h).elim, fun h => (hdm h).elim⟩
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos dm hm
    have he := tab ⟨d,dl⟩ dpos hh
    have hdiv := Nat.lcm_dvd (pref_dvd fun j hj => (prev j hj).mp) dm
    exact (Nat.not_le_of_gt hlt) (he.trans (Nat.le_of_dvd hm hdiv))
  have dm : ¬ d ∣ m := fun hm => hd ⟨fun _ => hm, fun _ => dn⟩
  refine ⟨d,Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dn,by decide⟩,
    fun h => dm (Nat.dvd_of_mem_divisors h)⟩,?_⟩
  intro c hc
  obtain ⟨hcm,hcn⟩ := Finset.mem_sdiff.mp hc
  have cm := Nat.dvd_of_mem_divisors hcm
  rcases lt_trichotomy c d with h | h | h
  · exact False.elim (hcn (Nat.mem_divisors.mpr ⟨(prev _ h).mpr cm,by decide⟩))
  · exact False.elim (dm (h ▸ cm))
  · exact h

theorem deep : Deep N := by
  classical
  have h (i : Fin N) : ∀ᶠ k : ℝ in atBot, (0 < i.val → divisorPowerSum i.val k < divisorPowerSum N k) := by
    by_cases hi : 0 < i.val
    · obtain ⟨d,hd,hf⟩ := witness hi i.isLt
      filter_upwards [eventually_wins hd hf] with k hk using fun _ => hk
    · exact Filter.Eventually.of_forall fun _ hi' => (hi hi').elim
  have all := (Filter.eventually_all).mpr h
  obtain ⟨K,hK⟩ := Filter.eventually_atBot.mp all
  refine ⟨by decide,min K 0,min_le_right ..,?_⟩
  intro k hk m hm hmn
  exact hK k (hk.le.trans (min_le_left ..)) ⟨m,hmn⟩ hm

end FourRecords
namespace FourRecords
open OMA.S_oeis_a328549

private abbrev tau (n : ℕ) : ℝ := n.divisors.card
private abbrev sig (n : ℕ) : ℝ := ((∑ d ∈ n.divisors, d : ℕ) : ℝ)

private theorem tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n := by
  exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩

private theorem sig_pos {n : ℕ} (hn : 0 < n) : 0 < sig n := by
  have h := (ArithmeticFunction.sigma_pos_iff (k:=1)).mpr hn
  rw [ArithmeticFunction.sigma_one_apply] at h
  exact_mod_cast h

private theorem sum0 (n : ℕ) : divisorPowerSum n 0 = tau n := by simp [divisorPowerSum,tau]
private theorem sum1 (n : ℕ) : divisorPowerSum n 1 = sig n := by simp [divisorPowerSum,sig]

private theorem rpower (x : ℝ) (hx : 0 ≤ x) (r : ℝ) (a b : ℕ)
    (h : r * a = b) : (x ^ r)^a = x^b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, h, Real.rpow_natCast]

private theorem sup_eval (n : ℕ) :
    (tau n / (n:ℝ)^(3/14:ℝ))^14 = (score .superior n : ℝ) := by
  rw [div_pow,rpower _ (by positivity) _ 14 3 (by norm_num)]
  simp [score,model,tau]

private theorem col_eval (n : ℕ) :
    (sig n / (n:ℝ)^(1+1/96:ℝ))^96 = (score .colossal n : ℝ) := by
  rw [div_pow,rpower _ (by positivity) _ 96 97 (by norm_num)]
  simp [score,model,sig,div_pow,pow_succ (n:ℝ) 96,div_div]

private theorem mis_eval (n : ℕ) (hn : 0 < n) :
    (((n:ℝ)^(1-1/5:ℝ)*tau n)/sig n)^5 = (score .miserable n : ℝ) := by
  rw [div_pow,mul_pow,rpower _ (by positivity) _ 5 4 (by norm_num)]
  have ns : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ss := (sig_pos hn).ne'
  simp only [score,model,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  change (n:ℝ)^4 * (tau n)^5 / (sig n)^5 = (tau n / (sig n / n))^5 / n
  field_simp

theorem superior : Superior N := by
  refine ⟨by decide,3/14,by norm_num,?_⟩
  intro m hm
  rw [sum0,sum0]
  change tau m / (m:ℝ)^(3/14:ℝ) ≤ tau N / (N:ℝ)^(3/14:ℝ)
  have hn : 0 < N := by decide
  have hm' : 0 < m := by omega
  apply (pow_le_pow_iff_left₀
    (div_nonneg (tau_pos hm').le (Real.rpow_nonneg (Nat.cast_nonneg m) _))
    (div_nonneg (tau_pos hn).le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (by decide : 14 ≠ 0)).mp
  rw [sup_eval,sup_eval]
  exact_mod_cast score_max .superior m (by omega)

theorem colossal : Colossal N := by
  refine ⟨by decide,1/96,by norm_num,?_⟩
  intro m hm
  rw [sum1,sum1]
  change sig m / (m:ℝ)^(1+1/96:ℝ) ≤ sig N / (N:ℝ)^(1+1/96:ℝ)
  have hn : 0 < N := by decide
  have hm' : 0 < m := by omega
  apply (pow_le_pow_iff_left₀
    (div_nonneg (sig_pos hm').le (Real.rpow_nonneg (Nat.cast_nonneg m) _))
    (div_nonneg (sig_pos hn).le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (by decide : 96 ≠ 0)).mp
  rw [col_eval,col_eval]
  exact_mod_cast score_max .colossal m (by omega)

theorem miserable : Miserable N := by
  refine ⟨by decide,1/5,by norm_num,?_⟩
  intro m hm
  have hn : 0 < N := by decide
  let w (n : ℕ) : ℝ := (n:ℝ)^(1-1/5:ℝ) * tau n
  have wp (n : ℕ) (h : 0 < n) : 0 < w n :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast h) _) (tau_pos h)
  have hle : w m / sig m ≤ w N / sig N := by
    apply (pow_le_pow_iff_left₀ (div_nonneg (wp m hm).le (sig_pos hm).le)
      (div_nonneg (wp N hn).le (sig_pos hn).le) (by decide : 5 ≠ 0)).mp
    change (((m:ℝ)^_*tau m)/sig m)^5 ≤ (((N:ℝ)^_*tau N)/sig N)^5
    rw [mis_eval _ hm,mis_eval _ hn]
    exact_mod_cast score_max .miserable m hm
  rw [sum0,sum0,sum1,sum1]
  exact (div_le_div_iff₀ (wp N hn) (wp m hm)).mpr (by
    have hh := (div_le_div_iff₀ (sig_pos hm) (sig_pos hn)).mp hle
    linarith only [hh])

end FourRecords

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328549.main) := by
  intro h
  have hmem := (h FourRecords.N).mp (Or.inr ⟨FourRecords.superior, FourRecords.colossal,
    FourRecords.deep, FourRecords.miserable⟩)
  exact (by decide : FourRecords.N ∉ ([1,2,6,12,60,120,360,2520,5040,55440,720720,1441440] : List ℕ)) hmem
