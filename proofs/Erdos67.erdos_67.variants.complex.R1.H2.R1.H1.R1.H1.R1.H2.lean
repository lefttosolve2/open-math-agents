import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1

/-! Minor arc estimate using averages over prime dilations.
The variance calculation is adapted from proofs/oeis-a082300.lean, Apache-2.0.
The exponential sum lemmas are adapted from
proofs/Erdos287.erdos_287.variants.prime_conjecture.R1.H1.R1.H1.lean, Apache-2.0. -/

open Finset ComplexConjugate
namespace MinorArcEstimate

lemma card_dvd (X p : ℕ) : ((Icc 1 X).filter (fun n => p ∣ n)).card = X / p := Nat.Ioc_filter_dvd_card_eq_div X p

lemma TK (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (X : ℕ) (hX : Q.card ≤ X) :
    (∑ n ∈ Icc 1 X, ((∑ p ∈ Q, if p ∣ n then (1:ℝ) else 0) - ∑ p ∈ Q, 1 / (p:ℝ)) ^ 2) ≤
      3 * X * (∑ p ∈ Q, 1 / (p:ℝ)) := by
  set E := ∑ p ∈ Q, 1 / (p:ℝ) with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => by positivity
  set om : ℕ → ℝ := fun n => ∑ p ∈ Q, if p ∣ n then (1:ℝ) else 0 with hom
  have s1 : ∑ n ∈ Icc 1 X, om n = ∑ p ∈ Q, ((X / p : ℕ):ℝ) := by
    rw [hom, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← card_dvd, card_filter]; push_cast; rfl
  have s1' : X * E - Q.card ≤ ∑ n ∈ Icc 1 X, om n := by
    rw [s1, hE, mul_sum, card_eq_sum_ones]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp0 := (hQ p hp).pos
    have h := Nat.lt_div_mul_add (a := X) hp0
    have h2 : (X:ℝ) / p < (X / p : ℕ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast hp0)]
      have h10 : X < (X / p + 1) * p := by rw [add_mul, one_mul]; exact h
      exact_mod_cast h10
    rw [mul_one_div]; linarith
  have s2 : ∑ n ∈ Icc 1 X, om n ^ 2 ≤ X * E^2 + X * E := by
    have e : ∑ n ∈ Icc 1 X, om n ^ 2 = ∑ p ∈ Q, ∑ p' ∈ Q, ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p' ∣ n then (1:ℝ) else 0) := by
      simp only [hom, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
    rw [e]
    have hb : ∀ p ∈ Q, ∀ p' ∈ Q, ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p' ∣ n then (1:ℝ) else 0) ≤ X * (1 / (p:ℝ) * (1 / (p':ℝ))) + if p = p' then X * (1 / (p:ℝ)) else 0 := by
      intro p hp p' hp'
      by_cases h : p = p'
      · subst h
        rw [if_pos rfl]
        have : ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p ∣ n then (1:ℝ) else 0) = ((X / p : ℕ) : ℝ) := by
          rw [← card_dvd, card_filter]; push_cast
          exact sum_congr rfl fun n _ => by split_ifs <;> simp
        rw [this]
        have h1 : ((X / p : ℕ) : ℝ) ≤ X / p := Nat.cast_div_le
        have : 0 ≤ X * (1 / (p:ℝ) * (1 / (p:ℝ))) := by positivity
        have e9 : (X:ℝ) * (1 / (p:ℝ)) = X / p := by ring
        rw [e9]; linarith
      · rw [if_neg h, add_zero]
        have : ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p' ∣ n then (1:ℝ) else 0) = ((X / (p * p') : ℕ) : ℝ) := by
          rw [← card_dvd, card_filter]; push_cast
          refine sum_congr rfl fun n _ => ?_
          have hco : Nat.Coprime p p' := (Nat.coprime_primes (hQ p hp) (hQ p' hp')).2 h
          by_cases h1 : p ∣ n <;> by_cases h2 : p' ∣ n
          · rw [if_pos h1, if_pos h2, if_pos (hco.mul_dvd_of_dvd_of_dvd h1 h2)]; norm_num
          · rw [if_neg h2, if_neg (fun h' => h2 ((Dvd.intro_left p rfl).trans h'))]; ring
          · rw [if_neg h1, if_neg (fun h' => h1 ((Dvd.intro p' rfl).trans h'))]; ring
          · rw [if_neg h1, if_neg (fun h' => h1 ((Dvd.intro p' rfl).trans h'))]; ring
        rw [this]
        have h1 : ((X / (p * p') : ℕ) : ℝ) ≤ X / ((p * p' : ℕ):ℝ) := Nat.cast_div_le
        refine h1.trans (le_of_eq ?_)
        push_cast; field_simp
    refine (sum_le_sum fun p hp => sum_le_sum fun p' hp' => hb p hp p' hp').trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    congr 1
    · rw [hE, sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun p _ => by rw [mul_sum]
    · rw [hE, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_ite_eq Q p, if_pos hp]
  have s3 : ∑ n ∈ Icc 1 X, (om n - E)^2 ≤ 3 * X * E := by
    have e : ∑ n ∈ Icc 1 X, (om n - E)^2 = ∑ n ∈ Icc 1 X, om n ^ 2 - 2 * E * ∑ n ∈ Icc 1 X, om n + X * E^2 := by
      rw [mul_sum, ← sum_sub_distrib]
      have : (X:ℝ) * E^2 = ∑ n ∈ Icc 1 X, E^2 := by simp
      rw [this, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    rw [e]
    have : (Q.card : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith [mul_le_mul_of_nonneg_left s1' hE0, mul_le_mul_of_nonneg_left this hE0]
  exact s3

noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hpi : Real.pi≠0 := ne_of_gt Real.pi_pos
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈Finset.range N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
lemma linear_sum (α : ℝ) (a d : ℤ) (q : ℕ) (hc : Int.gcd a q = 1)
    (hd : d ≠ 0) (hdq : d.natAbs < q) (hnear : |(d : ℝ)| * |(q : ℝ) * α - a| ≤ 1 / 2)
    (N : ℕ) : ‖∑ n ∈ range N, bvExp ((n : ℝ) * (d * α))‖ ≤ q := by
  let k := round ((d : ℝ) * α)
  let u : ℝ := d * α - k
  have hu : |u| ≤ 1 / 2 := abs_sub_round _
  have hne : d * a - q * k ≠ 0 := by
    intro h
    have hdiv : (q : ℤ) ∣ d * a := ⟨k, sub_eq_zero.mp h⟩
    have hcop := (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm
    have hle := Int.natAbs_le_of_dvd_ne_zero (hcop.dvd_of_dvd_mul_right hdiv) hd
    simpa using (not_le.mpr hdq) hle
  have hi : (1 : ℤ) ≤ |d * a - (q : ℤ) * k| := by have := abs_pos.mpr hne; omega
  have hi' : (1 : ℝ) ≤ |(d : ℝ) * a - q * k| := by exact_mod_cast hi
  have heq : (d : ℝ) * a - q * k = q * u - d * (q * α - a) := by dsimp [u]; ring
  rw [heq] at hi'
  have htri' := abs_sub_le ((q : ℝ) * u) 0 ((d : ℝ) * ((q : ℝ) * α - a))
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)] at htri'
  have hqu : 1 / 2 ≤ (q : ℝ) * |u| := by linarith
  have hu0 : u ≠ 0 := by intro h; simp [h] at hqu; linarith
  have hper (n : ℕ) : bvExp ((n : ℝ) * (d * α)) = bvExp ((n : ℝ) * u) := by
    have he : (n : ℝ) * (d * α) = n * u + (n * k : ℤ) := by dsimp [u]; push_cast; ring
    rw [he, bvExp_add]
    have hki (i : ℤ) : bvExp i = 1 := by
      rw [bvExp, ← Complex.exp_int_mul_two_pi_mul_I i]
      congr 1
      push_cast
      ring
    rw [hki, mul_one]
  simp_rw [hper]
  refine (exponential_sum_bound N hu hu0).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < 2 * |u|)).mpr
  linarith

lemma weighted_sum (f g : ℕ → ℂ) {A B Q : ℝ} (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ A) (hdf : ∀ i, ‖f (i+1) - f i‖ ≤ B)
    (hg : ∀ N, ‖∑ i ∈ range N, g i‖ ≤ Q) (N : ℕ) :
    ‖∑ i ∈ range N, f i * g i‖ ≤ (A + N * B) * Q := by
  have he := sum_range_by_parts f g N
  simp only [smul_eq_mul] at he
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hfirst := mul_le_mul (hf (N-1)) (hg N) (norm_nonneg _) ((norm_nonneg _).trans (hf 0))
  have hs : ‖∑ i ∈ range (N-1), (f (i+1)-f i) * ∑ j ∈ range (i+1), g j‖ ≤ (N:ℝ) * (B*Q) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (N-1), B*Q := sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hdf i) (hg _) (norm_nonneg _) hB
      _ ≤ _ := by
        simp only [sum_const,card_range,nsmul_eq_mul]
        gcongr
        exact Nat.sub_le _ _
  rw [norm_mul]
  nlinarith

noncomputable def window (b : ℤ → ℂ) (H : ℕ) (x : ℤ) : ℂ :=
  ∑ j ∈ range H, b (x - j - 1)

lemma window_norm (b : ℤ → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) (H : ℕ) (x : ℤ) :
    ‖window b H x‖ ≤ H := by
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := range H) (fun j _ ↦ hb (x-j-1)))

lemma window_step (b : ℤ → ℂ) (H : ℕ) (x : ℤ) :
    window b H (x+1) - window b H x = b x - b (x-H) := by
  induction H with
  | zero => simp [window]
  | succ H ih =>
    simp only [window, sum_range_succ, Nat.cast_succ] at ih ⊢
    rw [show x+1-(H:ℤ)-1 = x-H by omega, show x-((H:ℤ)+1) = x-H-1 by omega]
    linear_combination ih

lemma window_lip (b : ℤ → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) (H p : ℕ) (x : ℤ) :
    ‖window b H (x+p) - window b H x‖ ≤ 2*p := by
  induction p with
  | zero => simp
  | succ p ih =>
    push_cast
    rw [← add_assoc]
    calc
      _ ≤ ‖window b H ((x+p)+1) - window b H (x+p)‖ + ‖window b H (x+p)-window b H x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [window_step]
        linarith [norm_sub_le (b (x+p)) (b (x+p-H)), hb (x+p), hb (x+p-H)]

lemma window_cross (b : ℤ → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) (H p r m : ℕ) :
    ‖window b H (p*(m+1)) * conj (window b H (r*(m+1))) -
      window b H (p*m) * conj (window b H (r*m))‖ ≤ 2*H*(p+r) := by
  let u := window b H
  change ‖u _ * conj (u _) - u _ * conj (u _)‖ ≤ _
  have h (v : ℕ) : ‖u (v*(m+1))-u (v*m)‖ ≤ 2*v := by
    simpa [mul_add] using window_lip b hb H v (v*m)
  have he : u (p*(m+1)) * conj (u (r*(m+1))) - u (p*m) * conj (u (r*m)) =
      (u (p*(m+1))-u (p*m))*conj (u (r*(m+1))) +
      u (p*m)*conj (u (r*(m+1))-u (r*m)) := by rw [map_sub]; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  calc
    _ ≤ (2*(p:ℝ))*H + H*(2*r) := by
      gcongr
      · exact h p
      · exact window_norm b hb H _
      · exact window_norm b hb H _
      · exact h r
    _ = _ := by ring


lemma prime_set (T : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ T ≤ ∑ p ∈ P, 1 / (p:ℝ) := by
  have hh := not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p : ℕ | p.Prime} (fun p ↦ 1/(p:ℝ)))
    (fun n ↦ Set.indicator_nonneg (fun p _ ↦ by positivity) n)
  obtain ⟨N,hN⟩ := ((hh.mp not_summable_one_div_on_primes).eventually_ge_atTop T).exists
  refine ⟨(range N).filter Nat.Prime, fun p hp ↦ (mem_filter.mp hp).2, ?_⟩
  simpa [sum_filter, Set.indicator_apply] using hN

lemma dilation_sum {V : Type*} [AddCommMonoid V] (F : ℕ → V) (X p : ℕ) (hp : 0 < p) (hF0 : F 0 = 0)
    (hF : ∀ n, X < n → F n = 0) :
    (∑ n ∈ (Icc 1 X).filter (p ∣ ·), F n) = ∑ m ∈ range (X+1), F (p*m) := by
  let S := (Icc 1 X).filter (fun m ↦ p*m ≤ X)
  have hsub : S ⊆ range (X+1) := by
    intro m hm
    exact mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hm).1).2; omega)
  have hsum : ∑ m ∈ S, F (p*m) = ∑ m ∈ range (X+1), F (p*m) := by
    apply sum_subset hsub
    intro m hm hn
    by_cases h : m = 0
    · simp [h,hF0]
    · apply hF
      by_contra! h'
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := mem_range.mp hm; omega⟩,h'⟩)
  rw [←hsum]
  symm
  apply sum_bij (fun m _ ↦ p*m)
  · intro m hm
    obtain ⟨hm,hx⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (mem_Icc.mp hm).1,hx⟩, dvd_mul_right ..⟩
  · intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro n hn
    obtain ⟨hn,m,rfl⟩ := mem_filter.mp hn
    have h := mem_Icc.mp hn
    have hm : m ≠ 0 := by rintro rfl; simp at h
    have hle : m ≤ p*m := Nat.le_mul_of_pos_left m hp
    exact ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h.2⟩,rfl⟩
  · intros; rfl

lemma correlation (b : ℤ → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) (H p r N q : ℕ)
    (α : ℝ) (a : ℤ) (hc : Int.gcd a q = 1) (hd : p ≠ r)
    (hdq : ((p:ℤ)-r).natAbs < q)
    (hnear : |((p:ℝ)-r)| * |(q:ℝ)*α-a| ≤ 1/2) :
    ‖∑ m ∈ range N, (window b H (p*m) * bvExp ((p:ℝ)*m*α)) *
        conj (window b H (r*m) * bvExp ((r:ℝ)*m*α))‖ ≤
      ((H:ℝ)^2 + N*(2*H*(p+r)))*q := by
  have hphase (m : ℕ) : bvExp ((p:ℝ)*m*α) * conj (bvExp ((r:ℝ)*m*α)) =
      bvExp ((m:ℝ)*(((p:ℤ)-r:ℤ)*α)) := by
    rw [conj_bvExp, ← bvExp_add]
    congr 1
    push_cast
    ring
  simp_rw [map_mul]
  have he (u v x y : ℂ) : u*v*(x*y) = (u*x)*(v*y) := by ring
  simp_rw [he (window b H _) (bvExp _) (conj (window b H _)) (conj (bvExp _)),hphase]
  apply weighted_sum _ _ (Nat.cast_nonneg q) (by positivity)
  · intro m
    rw [norm_mul,Complex.norm_conj,sq]
    exact mul_le_mul (window_norm b hb H _) (window_norm b hb H _) (norm_nonneg _) (Nat.cast_nonneg H)
  · exact window_cross b hb H p r
  · intro K
    apply linear_sum α a _ q hc (by exact_mod_cast sub_ne_zero.mpr (show (p:ℤ) ≠ r by exact_mod_cast hd)) hdq
    simpa using hnear

lemma bilinear_energy (P : Finset ℕ) (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ m ∈ range N, ‖∑ p ∈ P, F p m‖ ^ 2 ≤
      ∑ p ∈ P, ∑ r ∈ P, ‖∑ m ∈ range N, F p m * conj (F r m)‖ := by
  have hs (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hs, map_sum, sum_mul_sum, Complex.re_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  rw [← Complex.re_sum]
  exact Complex.re_le_norm _


lemma rearrange (F : ℕ → ℂ) (b : ℤ → ℂ) (Y H : ℕ) (hHY : H ≤ Y)
    (hb : ∀ x : ℤ, x < Y ∨ 2*(Y:ℤ) ≤ x → b x = 0) :
    (∑ n ∈ Ico Y (2*Y), b n * ∑ j ∈ range H, F (n+j+1)) =
      ∑ k ∈ Icc 1 (3*Y), window b H k * F k := by
  simp_rw [mul_sum,window,sum_mul]
  rw [sum_comm, sum_comm (s := Icc 1 (3*Y))]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  let S := (Icc 1 (3*Y)).filter (fun k : ℕ ↦ (Y:ℤ) ≤ (k:ℤ)-j-1 ∧ (k:ℤ)-j-1 < 2*Y)
  trans ∑ k ∈ S, b ((k:ℤ)-j-1) * F k
  · apply sum_bij (fun n _ ↦ n+j+1)
    · intro n hn
      have h := mem_Ico.mp hn
      apply mem_filter.mpr
      push_cast
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩
    · intros; omega
    · intro k hk
      obtain ⟨hk,hl,hu⟩ := mem_filter.mp hk
      exact ⟨k-j-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro n hn
      push_cast
      rw [show (n:ℤ)+j+1-j-1 = n by omega]
  · apply sum_subset (filter_subset ..)
    intro k hk hmem
    have h : ¬ ((Y:ℤ) ≤ (k:ℤ)-j-1 ∧ (k:ℤ)-j-1 < 2*Y) := fun h ↦ hmem (mem_filter.mpr ⟨hk,h⟩)
    rw [hb _ (by omega), zero_mul]

lemma polar (z : ℂ) :
    ‖conj z / (‖z‖:ℂ)‖ ≤ 1 ∧ conj z / (‖z‖:ℂ) * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  constructor
  · simp [hn.ne']
  · have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq] at h
    have hn0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_mul_eq_mul_div, div_eq_iff hn0, mul_comm (conj z) z, h]
    push_cast
    ring

lemma short_dual (g : ℕ → ℂ) (Y H : ℕ) (hHY : H ≤ Y) (α : ℝ) :
    ∃ b : ℤ → ℂ, (∀ x, ‖b x‖ ≤ 1) ∧ (∀ k : ℕ, k = 0 ∨ 3*Y < k → window b H k = 0) ∧
      (∑ n ∈ Ico Y (2*Y),
        ‖∑ j ∈ Icc 1 H, g (n+j)*Complex.exp (2*Real.pi*Complex.I*α*(j:ℂ))‖) =
      ‖∑ k ∈ Icc 1 (3*Y), window b H k * (g k * bvExp ((k:ℝ)*α))‖ := by
  let F (k : ℕ) := g k * bvExp ((k:ℝ)*α)
  let S (n : ℕ) := ∑ j ∈ range H, F (n+j+1)
  let b (x : ℤ) := if (Y:ℤ) ≤ x ∧ x < 2*Y then conj (S x.toNat) / (‖S x.toNat‖:ℂ) else 0
  have hb (x : ℤ) : ‖b x‖ ≤ 1 := by
    dsimp [b]; split_ifs; exact (polar _).1; simp
  have hsup (x : ℤ) (hx : x < Y ∨ 2*(Y:ℤ) ≤ x) : b x = 0 := if_neg (by omega)
  refine ⟨b,hb,?_,?_⟩
  · intro k hk
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    exact hsup _ (by omega)
  · have ident (n : ℕ) : (∑ j ∈ range H, F (n+j+1)) =
        bvExp ((n:ℝ)*α) * ∑ j ∈ Icc 1 H, g (n+j)*Complex.exp (2*Real.pi*Complex.I*α*(j:ℂ)) := by
      rw [mul_sum]
      apply sum_bij (fun j _ ↦ j+1)
      · intro j hj; have := mem_range.mp hj; exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intros; omega
      · intro j hj; have := mem_Icc.mp hj; exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
      · intro j hj
        dsimp [F]
        rw [show n+j+1=n+(j+1) by omega, Nat.cast_add,add_mul,bvExp_add]
        have he (k : ℕ) : bvExp ((k:ℝ)*α) = Complex.exp (2*Real.pi*Complex.I*α*(k:ℂ)) := by
          unfold bvExp
          congr 1
          push_cast
          ring
        rw [he (j+1)]
        ring
    have heq (n : ℕ) (hn : n ∈ Ico Y (2*Y)) : b n * S n = (‖S n‖ : ℂ) := by
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      have h : (Y:ℤ) ≤ n ∧ (n:ℤ) < 2*Y := by omega
      simpa [b,h] using (polar (S n)).2
    have he := rearrange F b Y H hHY hsup
    change _ = ‖∑ k ∈ Icc 1 (3*Y), window b H k * F k‖
    rw [←he]
    change _ = ‖∑ n ∈ Ico Y (2*Y), b n * S n‖
    rw [sum_congr rfl heq, ←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
    apply sum_congr rfl
    intro n hn
    simp [S,ident]


noncomputable def coeff (g : ℕ → ℂ) (b : ℤ → ℂ) (H : ℕ) (α : ℝ) (p m : ℕ) : ℂ :=
  g p * (window b H (p*m) * bvExp ((p:ℝ)*m*α))

lemma energy_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (X H q D : ℕ)
    (hD : ∀ p ∈ P, p ≤ D) (α : ℝ) (a : ℤ) (hc : Int.gcd a q = 1)
    (hsep : ∀ p ∈ P, ∀ r ∈ P, ((p:ℤ)-r).natAbs < q)
    (hnear : ∀ p ∈ P, ∀ r ∈ P, |((p:ℝ)-r)| * |(q:ℝ)*α-a| ≤ 1/2)
    (b : ℤ → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) (hs : ∀ k : ℕ, k = 0 ∨ X < k → window b H k = 0)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hsmall : (P.card:ℝ)^2 * (((H:ℝ)^2 + (X+1)*(4*H*D))*q) ≤ X*H^2) :
    ∑ m ∈ range (X+1), ‖∑ p ∈ P, coeff g b H α p m‖^2 ≤
      (X:ℝ)*H^2*((∑ p ∈ P, 1/(p:ℝ))+1) := by
  let L : ℝ := ((H:ℝ)^2 + (X+1)*(4*H*D))*q
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let A := coeff g b H α
  have hdiag (p : ℕ) (hP : p ∈ P) :
      ‖∑ m ∈ range (X+1), A p m * conj (A p m)‖ ≤ X*H^2*(1/(p:ℝ)) := by
    have he (m : ℕ) : ‖A p m * conj (A p m)‖ ≤ ‖window b H ((p*m:ℕ):ℤ)‖^2 := by
      simp [A,coeff,sq]
      apply mul_self_le_mul_self (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _) (hg p)
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun m _ ↦ he m)).trans ?_)
    rw [← dilation_sum (fun k ↦ ‖window b H k‖^2) X p (hp p hP).pos
      (by have hz : window b H 0 = 0 := hs 0 (Or.inl rfl); simp [hz]) (fun n hn ↦ by simp [hs n (Or.inr hn)])]
    calc
      _ ≤ ∑ _n ∈ (Icc 1 X).filter (p ∣ ·), (H:ℝ)^2 := sum_le_sum fun n _ ↦
        (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mpr (window_norm b hb H _)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,card_dvd]
        have hh : (((X/p:ℕ):ℝ)) ≤ (X:ℝ)/p := Nat.cast_div_le
        calc
          _ ≤ ((X:ℝ)/p)*H^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
          _ = _ := by ring
  have hoff (p : ℕ) (hP : p ∈ P) (r : ℕ) (hR : r ∈ P) (hd : p ≠ r) :
      ‖∑ m ∈ range (X+1), A p m * conj (A r m)‖ ≤ L := by
    let v (p m : ℕ) := window b H (p*m) * bvExp ((p:ℝ)*m*α)
    have iden (m : ℕ) : A p m * conj (A r m) = (g p * conj (g r))*(v p m * conj (v r m)) := by
      dsimp [A,coeff,v]; rw [map_mul]; ring
    simp_rw [iden, ←mul_sum, norm_mul]
    have hgr : ‖g p * conj (g r)‖ ≤ 1 := by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_one₀ (hg p) (norm_nonneg _) (hg r)
    have h0 := correlation b hb H p r (X+1) q α a hc hd (hsep _ hP _ hR) (hnear _ hP _ hR)
    have hp' : (p:ℝ) ≤ D := by exact_mod_cast hD p hP
    have hr' : (r:ℝ) ≤ D := by exact_mod_cast hD r hR
    calc
      _ ≤ ‖∑ m ∈ range (X+1), v p m * conj (v r m)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by simpa only [norm_mul] using hgr)
      _ ≤ _ := h0.trans (by
        dsimp [L]
        push_cast
        have he : 2*(H:ℝ)*(p+r) ≤ 4*H*D := by
                               nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp' hr') (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))) (Nat.cast_nonneg _))
  refine (bilinear_energy P (X+1) A).trans ?_
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ P, ((if p = r then (X:ℝ)*H^2*(1/(p:ℝ)) else 0) + L) := by
      apply sum_le_sum; intro p hP; apply sum_le_sum; intro r hR
      by_cases h : p = r
      · subst r; simpa using (hdiag p hP).trans (le_add_of_nonneg_right hL)
      · simpa [h] using hoff p hP r hR h
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
      have he (p : ℕ) (hp : p ∈ P) : (∑ r ∈ P, if p = r then (X:ℝ)*H^2*(1/(p:ℝ)) else 0) =
          (X:ℝ)*H^2*(1/(p:ℝ)) := by simp [hp]
      rw [sum_congr rfl he]
      rw [←mul_sum]
      dsimp [L] at *
      nlinarith


lemma combine (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (X H : ℕ) (hx : 1 ≤ X)
    (hc : P.card ≤ X) (α : ℝ) (b : ℤ → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hs : ∀ k : ℕ, k = 0 ∨ X < k → window b H k = 0)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hm : ∀ p m, g (p*m) = g p * g m)
    (E K : ℝ) (hE : E = ∑ p ∈ P, 1/(p:ℝ)) (hK : 0 ≤ K)
    (hvar : 3*E ≤ K^2) (hdi : 2*(E+1) ≤ K^2)
    (henergy : ∑ m ∈ range (X+1), ‖∑ p ∈ P, coeff g b H α p m‖^2 ≤ (X:ℝ)*H^2*(E+1)) :
    E * ‖∑ k ∈ Icc 1 X, window b H k * (g k * bvExp ((k:ℝ)*α))‖ ≤ 2 * X * H * K := by
  let G (k : ℕ) := window b H k * (g k * bvExp ((k:ℝ)*α))
  let w (n : ℕ) : ℝ := ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0
  have hE0 : 0 ≤ E := hE ▸ sum_nonneg fun _ _ ↦ by positivity
  have hG (k : ℕ) : ‖G k‖ ≤ H := by
    simp [G]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg k)).trans (window_norm b hb H _)
  have svar := TK P hp X hc
  change ∑ n ∈ Icc 1 X, (w n - _)^2 ≤ _ at svar
  rw [←hE] at svar
  have hsum : ∑ n ∈ Icc 1 X, |E-w n| ≤ X*K := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp
    have hh := sq_sum_le_card_mul_sum_sq (s := Icc 1 X) (f := fun n ↦ |E-w n|)
    simp only [sq_abs,sub_sq_comm E,Nat.card_Icc,Nat.add_sub_cancel] at hh
    calc
      _ ≤ _ := hh
      _ ≤ (X:ℝ)*(3*X*E) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg (X:ℝ))]
  have herr : ‖∑ n ∈ Icc 1 X, ((E-w n : ℝ):ℂ)*G n‖ ≤ X*H*K := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Icc 1 X, |E-w n| * H := sum_le_sum fun n _ ↦ by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr; exact hG _
      _ ≤ _ := by rw [←sum_mul]; nlinarith [mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  have hiden : ∑ n ∈ Icc 1 X, (w n:ℂ)*G n =
      ∑ m ∈ range (X+1), g m * ∑ p ∈ P, coeff g b H α p m := by
    simp only [w,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
    simp_rw [mul_sum]
    rw [sum_comm (s := range (X+1))]
    apply sum_congr rfl
    intro p hP
    calc
      _ = ∑ n ∈ (Icc 1 X).filter (p ∣ ·), G n := by
        rw [sum_filter]
        exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp
      _ = ∑ m ∈ range (X+1), G (p*m) := dilation_sum G X p (hp p hP).pos
        (by have hz : window b H 0 = 0 := hs 0 (Or.inl rfl); simp [G,hz])
        (fun n hn ↦ by simp [G,hs n (Or.inr hn)])
      _ = _ := sum_congr rfl fun m _ ↦ by simp [G,coeff,hm,Nat.cast_mul]; ring
  have hbil : ‖∑ n ∈ Icc 1 X, (w n:ℂ)*G n‖ ≤ X*H*K := by
    let U (m : ℕ) := ∑ p ∈ P, coeff g b H α p m
    rw [hiden]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun m ↦ ‖U m‖) fun m _ ↦ ?_).trans ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg m)
    · apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp
      have hh := sq_sum_le_card_mul_sum_sq (s := range (X+1)) (f := fun m ↦ ‖U m‖)
      rw [card_range, Nat.cast_add, Nat.cast_one] at hh
      have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
      have h0 : 0 ≤ (X:ℝ)*H^2*(E+1) := by positivity
      calc
        _ ≤ _ := hh
        _ ≤ ((X:ℝ)+1) * (X*H^2*(E+1)) := by gcongr
        _ ≤ (2*(X:ℝ)) * (X*H^2*(E+1)) := by gcongr; linarith
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hdi (mul_nonneg (sq_nonneg (X:ℝ)) (sq_nonneg (H:ℝ)))]
  have hsplit : (E:ℂ) * ∑ n ∈ Icc 1 X, G n =
      (∑ n ∈ Icc 1 X, ((E-w n:ℝ):ℂ)*G n) + ∑ n ∈ Icc 1 X, (w n:ℂ)*G n := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by push_cast; ring
  change E * ‖∑ n ∈ Icc 1 X, G n‖ ≤ _
  have heq := congrArg norm hsplit
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hE0] at heq
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  linarith


end MinorArcEstimate

open MinorArcEstimate

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro ε hε
  obtain ⟨P,hp,hPE⟩ := prime_set (max 1 (144/ε^2))
  let E : ℝ := ∑ p ∈ P, 1/(p:ℝ)
  have hE1 : 1 ≤ E := (le_max_left ..).trans hPE
  have hEpos : 0 < E := by linarith
  have hsize := (div_le_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right ..).trans hPE)
  let K := ε*E/6
  have h4 : 4*E ≤ K^2 := by
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_right hsize hEpos.le]
  let D := P.sup id
  have hD (p : ℕ) (h : p ∈ P) : p ≤ D := Finset.le_sup (f := id) h
  let c := (P.card:ℝ)^2*(1+8*D)
  let W (H : ℕ) : ℝ := Real.log H ^ (3/2:ℝ)
  have hlim : Filter.Tendsto W Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (max c (2*D+1)))
  refine ⟨max N 1,?_⟩
  intro H hH
  have hH1 : 1 ≤ H := (le_max_right ..).trans hH
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH1
  have hW := hN H ((le_max_left ..).trans hH)
  have hWD : 2*(D:ℝ)+1 ≤ W H := (le_max_right ..).trans hW
  have hWc : c ≤ W H := (le_max_left ..).trans hW
  have hWp : 0 < W H := by linarith [Nat.cast_nonneg D (α := ℝ)]
  refine ⟨max H P.card,?_⟩
  intro Y hY g _ hm hg α a q hc hlo hhi hnear
  change W H < q at hlo
  change (q:ℝ) ≤ H / W H at hhi
  change |(q:ℝ)*α-a| ≤ W H / H at hnear
  have hHY : H ≤ Y := (le_max_left ..).trans hY
  let X := 3*Y
  obtain ⟨b,hb,hs,hdual⟩ := short_dual g Y H hHY α
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hHX : (H:ℝ) ≤ X := by exact_mod_cast (show H ≤ X by dsimp [X]; omega)
  have hX1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hqW := (le_div_iff₀ hWp).mp hhi
  have hdiff (p : ℕ) (hP : p ∈ P) (r : ℕ) (hR : r ∈ P) : |(p:ℝ)-r| ≤ D := by
    have h1 : (p:ℝ) ≤ D := by exact_mod_cast hD p hP
    have h2 : (r:ℝ) ≤ D := by exact_mod_cast hD r hR
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg p (α := ℝ)], by linarith [Nat.cast_nonneg r (α := ℝ)]⟩
  have hsep (p : ℕ) (hP : p ∈ P) (r : ℕ) (hR : r ∈ P) : ((p:ℤ)-r).natAbs < q := by
    have hu : ((p:ℤ)-r).natAbs ≤ D := by
      rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
      exact_mod_cast hdiff p hP r hR
    have hdq : (D:ℝ) < q := by linarith [Nat.cast_nonneg D (α := ℝ)]
    exact lt_of_le_of_lt hu (by exact_mod_cast hdq)
  have hn (p : ℕ) (hP : p ∈ P) (r : ℕ) (hR : r ∈ P) : |(p:ℝ)-r| * |(q:ℝ)*α-a| ≤ 1/2 := by
    calc
      _ ≤ D * (W H / H) := mul_le_mul (hdiff p hP r hR) hnear (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [←mul_div_assoc,div_le_iff₀ hHp]
        nlinarith [mul_le_mul_of_nonneg_right (show 2*(D:ℝ) ≤ q by linarith) hWp.le]
  have hsmall : (P.card:ℝ)^2 * (((H:ℝ)^2 + (X+1)*(4*H*D))*q) ≤ X*H^2 := by
    have hsize' : (H:ℝ)^2 + (X+1)*(4*H*D) ≤ X*H*(1+8*D) := by
      nlinarith [mul_le_mul_of_nonneg_right hHX hHp.le, mul_le_mul_of_nonneg_right
        (show (X:ℝ)+1 ≤ 2*X by linarith) (show 0 ≤ 4*(H:ℝ)*D by positivity)]
    calc
      _ ≤ (P.card:ℝ)^2 * (X*H*(1+8*D)*q) := by gcongr
      _ = (X:ℝ)*H*(q*c) := by dsimp [c]; ring
      _ ≤ (X:ℝ)*H*(q*W H) := by gcongr
      _ ≤ (X:ℝ)*H*H := by gcongr
      _ = _ := by ring
  have henergy := energy_bound P hp X H q D hD α a hc hsep hn b hb hs g hg hsmall
  have hcc : P.card ≤ X := by
    have := (le_max_right H P.card).trans hY
    dsimp [X]; omega
  have hfinal := combine P hp X H hx hcc α b hb hs g hg hm E K rfl
    (by dsimp [K]; positivity) (by linarith) (by linarith) henergy
  rw [hdual]
  apply le_of_mul_le_mul_left (a := E) _ hEpos
  exact hfinal.trans_eq (by dsimp [K,X]; push_cast; ring)
