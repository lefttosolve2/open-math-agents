import OMAStatements.S_oeis_a059777

/-!
The convergents agree coefficientwise with ratios of shifted triangular
series. The Gauss product for the triangular series follows from a finite
Gaussian binomial identity. Every limiting step is expressed as agreement
through a specified degree, so the argument uses only finite sums and products.
-/

namespace OMA.ContinuedFraction
open OMA.S_oeis_a059777
open PowerSeries

private abbrev PS := PowerSeries ℚ
private noncomputable abbrev coeff (n : ℕ) := (PowerSeries.coeff n : PS →ₗ[ℚ] ℚ)

private def Agree (n : ℕ) (f g : PS) : Prop :=
  ∀ j≤ n, coeff j f=coeff j g

private lemma Agree.refl (n : ℕ) (f : PS) : Agree n f f := fun _ _ => rfl
private lemma Agree.symm {n : ℕ} {f g : PS} (h : Agree n f g) : Agree n g f :=
  fun j hj => (h j hj).symm
private lemma Agree.trans {n : ℕ} {f g h : PS} (e : Agree n f g) (e' : Agree n g h) :
    Agree n f h := fun j hj => (e j hj).trans (e' j hj)
private lemma Agree.of_le {m n : ℕ} {f g : PS} (h : Agree n f g) (e : m≤ n) : Agree m f g :=
  fun j hj => h j (hj.trans e)

private lemma Agree.add {n : ℕ} {f g f' g' : PS} (e : Agree n f g) (e' : Agree n f' g') :
    Agree n (f+f') (g+g') := by intro j hj; simp only [map_add,e j hj,e' j hj]
private lemma Agree.sub {n : ℕ} {f g f' g' : PS} (e : Agree n f g) (e' : Agree n f' g') :
    Agree n (f-f') (g-g') := by intro j hj; simp only [map_sub,e j hj,e' j hj]

private lemma Agree.mul {n : ℕ} {f g f' g' : PS} (e : Agree n f g) (e' : Agree n f' g') :
    Agree n (f*f') (g*g') := by
  intro j hj
  simp only [coeff,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [show (PowerSeries.coeff i.1) f=(PowerSeries.coeff i.1) g from e i.1 (by omega),
    show (PowerSeries.coeff i.2) f'=(PowerSeries.coeff i.2) g' from e' i.2 (by omega)]

private lemma Agree.inv {n : ℕ} {f g : PS} (h : Agree n f g)
    (hf : constantCoeff f≠0) (hg : constantCoeff g≠0) :
    Agree n f⁻¹ g⁻¹ := by
  have e := (Agree.refl n f⁻¹).mul (h.mul (Agree.refl n g⁻¹))
  rw [←mul_assoc,PowerSeries.inv_mul_cancel f hf,one_mul,
    PowerSeries.mul_inv_cancel g hg,mul_one] at e
  exact e.symm

private noncomputable def T : PS := -X

private lemma Tconst : constantCoeff T=0 := by simp [T]

private lemma coeff_high {i j : ℕ} (h : i< j) (g : PS) : coeff i (T^j*g)=0 := by
  have e : T^j*g = PowerSeries.C ((-1:ℚ)^j)*(X^j*g) := by
    have ht : T=PowerSeries.C (-1)*X := by simp [T]
    rw [ht,mul_pow,map_pow,mul_assoc]
  rw [e,coeff,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_neg (by omega),mul_zero]

private lemma Agree.high {n j : ℕ} (h : n< j) (g : PS) : Agree n (T^j*g) 0 := by
  intro i hi
  rw [coeff_high (hi.trans_lt h),map_zero]

private lemma pow_const {n : ℕ} (h : n≠0) : constantCoeff (T^n)=0 := by simp [Tconst,h]

private lemma T_ne : (T : PS)≠0 := by
  intro h
  have e := congrArg (PowerSeries.coeff 1) h
  simp [T,PowerSeries.coeff_X] at e

private noncomputable def fac (n : ℕ) : PS := ∏ i ∈ Finset.range n, (1-T^(i+1))

private noncomputable def plus (n : ℕ) : PS := ∏ i ∈ Finset.range n, (1+T^(i+1))

private lemma fac_step (n : ℕ) : fac (n+1)=fac n*(1-T^(n+1)) := Finset.prod_range_succ _ _

private lemma plus_step (n : ℕ) : plus (n+1)=plus n*(1+T^(n+1)) := Finset.prod_range_succ _ _

private lemma fac_const (n : ℕ) : constantCoeff (fac n)=1 := by
  simp [fac,Tconst,map_prod]

private lemma poly_stable {n m k : ℕ} (hn : n≤ m) (hm : m≤ k) : Agree n (fac m) (fac k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => exact Agree.refl _ _
  | succ r ih =>
    rw [Nat.add_succ,fac_step]
    apply ih.trans
    have hs : Agree n (T^(m+r+1)) 0 := by simpa only [mul_one] using Agree.high (by omega) (1:PS)
    have he := (Agree.refl n (1:PS)).sub hs
    rw [sub_zero] at he
    simpa only [mul_one] using (Agree.refl n (fac (m+r))).mul he.symm

private lemma plus_stable {n m k : ℕ} (hn : n≤ m) (hm : m≤ k) : Agree n (plus m) (plus k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => exact Agree.refl _ _
  | succ r ih =>
    rw [Nat.add_succ,plus_step]
    apply ih.trans
    have hs : Agree n (T^(m+r+1)) 0 := by simpa only [mul_one] using Agree.high (by omega) (1:PS)
    have he := (Agree.refl n (1:PS)).add hs
    rw [add_zero] at he
    simpa only [mul_one] using (Agree.refl n (plus (m+r))).mul he.symm

private def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

private def tri0 (n : ℕ) := tri (n-1)
private lemma tri0_step (n : ℕ) : tri0 (n+1)=tri0 n+n := by
  cases n <;> rfl

private lemma tri_ge (n : ℕ) : n≤ tri n := by cases n <;> simp [tri]

private lemma tri_form (n : ℕ) : 2*(tri n:ℤ)=(n:ℤ)*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tri,Nat.cast_add,Nat.cast_one]; linear_combination ih

private lemma tri0_form (n : ℕ) : 2*(tri0 n:ℤ)=(n:ℤ)*(n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    change 2*(tri n:ℤ)=((n+1:ℕ):ℤ)*(((n+1:ℕ):ℤ)-1)
    push_cast
    linear_combination tri_form n

private abbrev K := FractionRing PS
private noncomputable def lift : PS →+* K := algebraMap PS K
private lemma lift_inj : Function.Injective lift := IsFractionRing.injective PS K

private noncomputable abbrev x : K := lift T
private lemma x_ne : x≠0 := by
  intro h
  exact T_ne (lift_inj (by simpa only [map_zero] using h))

private noncomputable def fK (n : ℕ) : K := lift (fac n)

private lemma fK_step (n : ℕ) : fK (n+1)=fK n*(1-x^(n+1)) := by
  simp only [fK,fac_step,map_mul,map_sub,map_one,map_pow]

private lemma fK_zero : fK 0=1 := by simp [fK,fac]

private lemma fK_ne (n : ℕ) : fK n≠0 := by
  intro h
  have h0 : fac n=0 := lift_inj (show lift (fac n)=lift 0 by simpa only [map_zero] using (show lift (fac n)=0 from h))
  have e := congrArg (constantCoeff : PS →+* ℚ) h0
  simp [fac_const] at e

private noncomputable def B (r s : ℕ) : K := fK (r+s)/(fK r*fK s)
private noncomputable def binom (r s : ℕ) : PS := fac (r+s)*(fac r)⁻¹*(fac s)⁻¹

private lemma lift_inv_fac (n : ℕ) : lift (fac n)⁻¹ = (fK n)⁻¹ := by
  rw [←one_div]
  apply (eq_div_iff (fK_ne n)).mpr
  rw [fK,←map_mul,PowerSeries.inv_mul_cancel _ (by simp [fac_const]),map_one]

private lemma lift_binom (r s : ℕ) : lift (binom r s)=B r s := by
  simp only [binom,B,map_mul,lift_inv_fac]
  change fK (r+s)*(fK r)⁻¹*(fK s)⁻¹ = fK (r+s)/(fK r*fK s)
  field_simp [fK_ne]

private lemma B_left (n : ℕ) : B 0 n=1 := by simp [B,fK_zero,fK_ne]
private lemma B_right (n : ℕ) : B n 0=1 := by simp [B,fK_zero,fK_ne]

private lemma B_pascal (r s : ℕ) :
    B (r+1) (s+1)=B (r+1) s+x^(s+1)*B r (s+1) := by
  have hn : fK (r+1)*fK (s+1)≠0 := mul_ne_zero (fK_ne _) (fK_ne _)
  apply mul_left_cancel₀ hn
  have h0 : (fK (r+1)*fK (s+1))*B (r+1) (s+1)=fK ((r+s+1)+1) := by
    unfold B
    rw [show r+1+(s+1)=(r+s+1)+1 by omega,mul_div_cancel₀ _ hn]
  have h1 : (fK (r+1)*fK (s+1))*B (r+1) s=fK (r+s+1)*(1-x^(s+1)) := by
    unfold B
    rw [fK_step s,show r+1+s=r+s+1 by omega]
    field_simp [fK_ne]
  have h2 : (fK (r+1)*fK (s+1))*B r (s+1)=fK (r+s+1)*(1-x^(r+1)) := by
    unfold B
    rw [fK_step r,←Nat.add_assoc]
    field_simp [fK_ne]
  rw [h0,mul_add,h1,
    show (fK (r+1)*fK (s+1))*(x^(s+1)*B r (s+1)) =
      x^(s+1)*((fK (r+1)*fK (s+1))*B r (s+1)) by ring,
    h2,fK_step (r+s+1),show (r+s+1)+1=(r+1)+(s+1) by omega,pow_add]
  ring

private noncomputable def term (z : K) (n k : ℕ) := z^k*x^tri0 k*B k (n-k)

private lemma term_zero (z : K) (n : ℕ) : term z n 0=1 := by simp [term,tri0,tri,B_left]

private lemma term_last (z : K) (n : ℕ) : term z n n=z^n*x^tri0 n := by simp [term,B_right]

private lemma term_edge (z : K) (n : ℕ) :
    term z (n+1) (n+1)=term z n n*(z*x^n) := by
  rw [term_last,term_last,pow_succ z,tri0_step,pow_add]
  ring

private lemma term_inner (z : K) (n k : ℕ) (hk : k< n) :
    term z (n+1) (k+1)=term z n (k+1)+term z n k*(z*x^n) := by
  have e : n+1-(k+1)=(n-(k+1))+1 := by omega
  unfold term
  rw [e,B_pascal k (n-(k+1))]
  rw [show n-(k+1)+1=n-k by omega]
  rw [mul_add,show z^(k+1)*x^tri0 (k+1)*(x^(n-k)*B k (n-k)) =
    z^(k+1)*x^(tri0 (k+1)+(n-k))*B k (n-k) by rw [pow_add]; ring]
  rw [tri0_step,show tri0 k+k+(n-k)=tri0 k+n by omega,pow_add,pow_succ z]
  ring

private lemma qbinom (z : K) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1+z*x^i)) = ∑ k ∈ Finset.range (n+1), term z n k := by
  induction n with
  | zero => simp [term_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,mul_add,mul_one,Finset.sum_mul,
      Finset.sum_range_succ (term z (n+1)),
      Finset.sum_range_succ' (term z (n+1)),
      Finset.sum_range_succ' (term z n),
      Finset.sum_range_succ (fun k => term z n k*(z*x^n)),
      term_zero,term_zero,term_edge]
    have e : (∑ k ∈ Finset.range n, term z (n+1) (k+1)) =
        ∑ k ∈ Finset.range n, (term z n (k+1)+term z n k*(z*x^n)) :=
      Finset.sum_congr rfl (fun k hk => term_inner z n k (Finset.mem_range.mp hk))
    rw [e,Finset.sum_add_distrib]
    ac_rfl

private def centered (n k : ℕ) : ℕ := if n≤ k then tri (k-n) else tri (n-k-1)

private lemma centered_exp (n k : ℕ) (hn : 0< n) :
    tri0 n+tri0 k=(n-1)*k+centered n k := by
  have a := tri0_form n
  have b := tri0_form k
  have e : 2*(centered n k:ℤ) = ((k:ℤ)-(n:ℤ))*((k:ℤ)-(n:ℤ)+1) := by
    unfold centered
    by_cases hk : n≤ k
    · rw [if_pos hk]
      have h := tri_form (k-n)
      rw [Nat.cast_sub hk] at h
      exact h
    · rw [if_neg hk]
      have h := tri_form (n-k-1)
      rw [Nat.cast_sub (by omega : 1≤ n-k),Nat.cast_sub (by omega : k≤ n),Nat.cast_one] at h
      linear_combination h
  have h : 2*((tri0 n:ℤ)+tri0 k-(((n:ℤ)-1)*k+centered n k))=0 := by
    linear_combination a+b-e
  have h' : (tri0 n:ℤ)+tri0 k = (((n:ℤ)-1)*k+centered n k) := by omega
  rw [←Nat.cast_one (R:=ℤ),←Nat.cast_sub (by omega : 1≤ n)] at h'
  exact_mod_cast h'

private lemma sum_range_index (n : ℕ) : (∑ i ∈ Finset.range n, i)=tri0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ,tri0_step,ih]

private noncomputable def plus0 (n : ℕ) : PS := ∏ i ∈ Finset.range n, (1+T^i)

private lemma plus0_step (n : ℕ) : plus0 (n+1) = 2*plus n := by
  unfold plus0 plus
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  ring

private lemma central_product (n : ℕ) (hn : 0< n) :
    plus0 n*plus n = ∑ k ∈ Finset.range (2*n+1), T^(centered n k)*binom k (2*n-k) := by
  let z : K := (x^(n-1))⁻¹
  have hnz : x^(n-1)≠0 := pow_ne_zero _ x_ne
  have hplus :
      (∏ i ∈ Finset.range n, (1+z*x^(n+i))) =
        ∏ i ∈ Finset.range n, (1+x^(i+1)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [show n+i=(n-1)+(i+1) by omega,pow_add,show z=(x^(n-1))⁻¹ from rfl,←mul_assoc,inv_mul_cancel₀ hnz,one_mul]
  have hminus :
      x^tri0 n*(∏ i ∈ Finset.range n, (1+z*x^i)) =
        ∏ i ∈ Finset.range n, (1+x^i) := by
    have ed :
        (∏ i ∈ Finset.range n,x^(n-1-i)) = x^tri0 n := by
      rw [Finset.prod_pow_eq_pow_sum,Finset.sum_range_reflect (fun i => i),sum_range_index]
    rw [←ed,←Finset.prod_mul_distrib,←Finset.prod_range_reflect (fun i => 1+x^i)]
    apply Finset.prod_congr rfl
    intro i hi
    have h' := Finset.mem_range.mp hi
    have he : (n-1-i)+i=n-1 := by omega
    rw [mul_add,mul_one,show x^(n-1-i)*(z*x^i)=z*x^((n-1-i)+i) by rw [pow_add]; ring,
      he,show z=(x^(n-1))⁻¹ from rfl,inv_mul_cancel₀ hnz,add_comm]
  apply lift_inj
  calc
    lift (plus0 n*plus n) =
        x^tri0 n*(∏ i ∈ Finset.range (2*n), (1+z*x^i)) := by
      rw [two_mul,Finset.prod_range_add,←mul_assoc (x^tri0 n),hminus,hplus]
      simp only [plus0,plus,map_mul,map_prod,map_add,map_one,map_pow]
    _ = ∑ k ∈ Finset.range (2*n+1), x^tri0 n*term z (2*n) k := by
      rw [qbinom,Finset.mul_sum]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [term,map_mul,map_pow,lift_binom]
      have h : x^tri0 n*(z^k*x^tri0 k*B k (2*n-k)) =
          (z^k*x^(tri0 n+tri0 k))*B k (2*n-k) := by rw [pow_add]; ring
      rw [h,centered_exp n k hn,pow_add,pow_mul x (n-1) k,show z=(x^(n-1))⁻¹ from rfl,inv_pow,←mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hnz),one_mul]

private lemma Agree.sum {ι : Type*} (s : Finset ι) {f g : ι→PS}
    {n : ℕ} (h : ∀ i∈s, Agree n (f i) (g i)) : Agree n (∑ i∈s,f i) (∑ i∈s,g i) := by
  intro j hj
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi j hj)

private lemma fac_agree {n r s : ℕ} (hr : n≤ r) (hs : n≤ s) : Agree n (fac r) (fac s) := by
  rcases le_total r s with h | h
  · exact poly_stable hr h
  · exact (poly_stable hs h).symm

private lemma binom_agree {n r s N : ℕ} (hr : n≤ r) (hs : n≤ s) (hN : n≤ N) :
    Agree n (binom r s) (fac N)⁻¹ := by
  have a := fac_agree (r := r+s) (s := N) (by omega : n≤ r+s) hN
  have b := (fac_agree hr hN).inv (by simp [fac_const]) (by simp [fac_const])
  have c := (fac_agree hs hN).inv (by simp [fac_const]) (by simp [fac_const])
  simpa only [binom,PowerSeries.mul_inv_cancel (fac N) (by simp [fac_const]),one_mul]
    using (a.mul b).mul c

private noncomputable def triSum (n : ℕ) : PS := ∑ k ∈ Finset.range (n+1), T^tri k

private lemma triSum_agree {n m : ℕ} (h : n+1≤ m) :
    Agree n (∑ k ∈ Finset.range m, T^tri k) (triSum n) := by
  intro j hj
  simp only [triSum,map_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  have hh : n< i := by simpa using hi
  have lt : j < tri i := (hj.trans_lt hh).trans_le (tri_ge i)
  have he := coeff_high lt (1:PS)
  simpa only [mul_one] using he

private lemma centered_sum (N : ℕ) :
    (∑ k ∈ Finset.range (2*N+1), T^(centered N k)) =
      (∑ k ∈ Finset.range N, T^tri k) + ∑ k ∈ Finset.range (N+1), T^tri k := by
  rw [show 2*N+1=N+(N+1) by omega,Finset.sum_range_add]
  congr 1
  · rw [←Finset.sum_range_reflect (fun i => T^tri i)]
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_range.mp hk
    rw [centered,if_neg (by omega : ¬N≤ k),show N-k-1=N-1-k by omega]
  · apply Finset.sum_congr rfl
    intro k _
    rw [centered,if_pos (by omega : N≤ N+k),Nat.add_sub_cancel_left]

private lemma two_coeff (f : PS) (j : ℕ) : coeff j (2*f)=2*coeff j f := by
  rw [show (2:PS)=PowerSeries.C 2 by simp only [map_ofNat],PowerSeries.coeff_C_mul]

private lemma gauss_finite (n N : ℕ) (hN : 2*n+2≤ N) :
    Agree n (fac N*(plus N)^2) (triSum n) := by
  have pos : 0< N := by omega
  have hplus : Agree n (plus0 N*plus N) (2*(plus N)^2) := by
    have e : N=N-1+1 := by omega
    have q : plus0 N=2*plus (N-1) := by
      rw [show plus0 N=plus0 (N-1+1) from congrArg plus0 e,plus0_step]
    rw [q]
    have h := ((Agree.refl n (2:PS)).mul (plus_stable (by omega : n≤ N-1) (by omega : N-1≤ N))).mul
      (Agree.refl n (plus N))
    rw [show (2:PS)*plus N*plus N=2*(plus N)^2 by ring] at h
    exact h
  have hc :
      Agree n (∑ k ∈ Finset.range (2*N+1), T^(centered N k)*binom k (2*N-k))
        ((triSum n+triSum n)*(fac N)⁻¹) := by
    have approx :
        Agree n (∑ k ∈ Finset.range (2*N+1), T^(centered N k)*binom k (2*N-k))
          (∑ k ∈ Finset.range (2*N+1), T^(centered N k)*(fac N)⁻¹) := by
      apply Agree.sum
      intro k hk
      by_cases hh : n< centered N k
      · exact (Agree.high hh _).trans (Agree.high hh _).symm
      · have hb : n≤ k ∧ n≤2*N-k := by
          by_cases kn : N≤ k
          · have h := tri_ge (k-N)
            rw [centered,if_pos kn] at hh
            omega
          · have h := tri_ge (N-k-1)
            rw [centered,if_neg kn] at hh
            omega
        exact (Agree.refl n _).mul (binom_agree hb.1 hb.2 (by omega))
    apply approx.trans
    rw [←Finset.sum_mul,centered_sum]
    exact ((triSum_agree (by omega : n+1≤ N)).add (triSum_agree (by omega : n+1≤ N+1))).mul
      (Agree.refl _ _)
  rw [←central_product N pos] at hc
  have h := (hplus.symm.trans hc).mul (Agree.refl n (fac N))
  rw [mul_assoc (triSum n+triSum n),PowerSeries.inv_mul_cancel (fac N) (by simp [fac_const]),mul_one,
    ←two_mul,show (2:PS)*plus N^2*fac N=2*(fac N*plus N^2) by ring] at h
  intro j hj
  have he := h j hj
  rw [two_coeff,two_coeff] at he
  linarith

private noncomputable def uPartial (k n : ℕ) : PS :=
  ∑ i ∈ Finset.range n,T^(tri0 i+k*i)

private noncomputable def U (k : ℕ) : PS :=
  PowerSeries.mk fun n => coeff n (uPartial k (n+2))

private lemma u_approx (k n N : ℕ) (h : n+2≤ N) : Agree n (U k) (uPartial k N) := by
  intro j hj
  simp only [U,PowerSeries.coeff_mk,uPartial,map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega : j+2≤ N))
  intro i _ hi
  have hb : j+2≤ i := by simpa using hi
  have htri := tri_ge (i-1)
  have hz := coeff_high (i:=j) (j:=tri0 i+k*i) (by unfold tri0; omega) (1:PS)
  simpa only [mul_one] using hz

private lemma u_partial_step (k n : ℕ) :
    uPartial k (n+1) = 1+T^k*uPartial (k+1) n := by
  unfold uPartial
  rw [Finset.sum_range_succ',Finset.mul_sum]
  have e : T^(tri0 0+k*0)=1 := by simp [tri0,tri]
  rw [e,add_comm (a:=(1:PS))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←pow_add]
  congr 1
  change tri i+k*(i+1)=k+(tri0 i+(k+1)*i)
  have ht : tri i=tri0 i+i := tri0_step i
  rw [ht]
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

private lemma u_step (k : ℕ) : U k=1+T^k*U (k+1) := by
  apply PowerSeries.ext
  intro n
  have ha := u_approx k n (n+3) (by omega)
  have hb := (Agree.refl n (1:PS)).add
    ((Agree.refl n (T^k)).mul (u_approx (k+1) n (n+2) le_rfl)).symm
  exact ((ha.trans (by rw [u_partial_step]; exact Agree.refl _ _)).trans hb) n le_rfl

private lemma u1_form (n : ℕ) : Agree n (U 1) (triSum n) := by
  apply (u_approx 1 n (n+2) le_rfl).trans
  unfold uPartial
  have e (i : ℕ) : tri0 i+1*i=tri i := by
    rw [one_mul,←tri0_step]
    rfl
  simp only [e]
  exact triSum_agree (by omega)

private lemma u_const {k : ℕ} (hk : k≠0) : constantCoeff (U k)=1 := by
  conv_lhs => rw [u_step k]
  simp [pow_const hk]

private noncomputable def G (k : ℕ) : PS := U k-T*U (k+1)

private lemma G_const {k : ℕ} (hk : k≠0) : constantCoeff (G k)=1 := by
  simp [G,Tconst,u_const hk]

private lemma G_one : G 1=1 := by
  unfold G
  conv_lhs => rw [u_step 1]
  ring

private lemma G_zero : G 0=1+(1-T)*U 1 := by
  unfold G
  conv_lhs => rw [u_step 0]
  simp only [pow_zero,one_mul]
  ring

private lemma G_step (k : ℕ) :
    G k=(1+T^k)*G (k+1)-T^(k+2)*G (k+2) := by
  have e0 := u_step k
  have e1 := u_step (k+1)
  have e2 := u_step (k+2)
  unfold G
  simp only [pow_add, pow_one] at e1 e2 ⊢
  linear_combination e0-(1+T)*e1+T*e2

private noncomputable def Q (k : ℕ) : PS := G k*(G (k+1))⁻¹

private lemma Q_const {k : ℕ} (hk : k≠0) : constantCoeff (Q k)=1 := by
  simp [Q,PowerSeries.constantCoeff_inv,G_const hk,G_const (by omega : k+1≠0)]

private lemma nonzero_of_const {f : PS} (hf : constantCoeff f≠0) : f≠0 :=
  fun h => hf (by rw [h,map_zero])

private lemma cancel_inv {f g : PS} (hf : constantCoeff f≠0) (h : f*g=1) :
    f⁻¹=g := by
  apply mul_left_cancel₀ (nonzero_of_const hf)
  rw [h,PowerSeries.mul_inv_cancel f hf]

private lemma Q_inv (k : ℕ) : (Q (k+1))⁻¹=G (k+2)*(G (k+1))⁻¹ := by
  apply cancel_inv (by simp [Q_const (by omega : k+1≠0)])
  unfold Q
  rw [←mul_assoc, mul_assoc (G (k+1)),PowerSeries.inv_mul_cancel _ (by simp [G_const]),
    mul_one,PowerSeries.mul_inv_cancel _ (by simp [G_const])]

private lemma Q_step (k : ℕ) : Q k=1+T^k-T^(k+2)*(Q (k+1))⁻¹ := by
  rw [Q_inv]
  conv_lhs => rw [Q,G_step]
  rw [sub_mul, mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [G_const]),mul_one]
  ring

private lemma q_step (k d : ℕ) : q k (d+1)=1+T^k-T^(k+2)*(q (k+1) d)⁻¹ := rfl

private lemma q_const {k : ℕ} (hk : k≠0) (d : ℕ) : constantCoeff (q k d)=1 := by
  cases d with
  | zero => simp [q]
  | succ d => simp [q_step,pow_const hk,pow_const (by omega : k+2≠0)]

private lemma q_approx (k d n : ℕ) (h : n< k+d) : Agree n (q k d) (Q k) := by
  induction d generalizing k with
  | zero =>
    rw [q,Q_step]
    have h₁ : Agree n (T^k) 0 := by
      simpa only [mul_one] using Agree.high (by omega : n< k) (1:PS)
    have h₂ : Agree n (T^(k+2)*(Q (k+1))⁻¹) 0 := Agree.high (by omega) _
    have e := ((Agree.refl n (1:PS)).add h₁).sub h₂
    simpa only [add_zero,sub_zero] using e.symm
  | succ d ih =>
    rw [q_step,Q_step]
    have ht := ih (k+1) (by omega)
    have inv := ht.inv (by simp [q_const (by omega : k+1≠0)])
      (by simp [Q_const (by omega : k+1≠0)])
    exact (Agree.refl _ _).sub ((Agree.refl _ _).mul inv)

private lemma Q_zero : Q 0-1=(1-T)*U 1 := by
  rw [Q,G_one,G_zero,inv_one,mul_one,add_sub_cancel_left]

private lemma cf_coeff (n : ℕ) :
    coeff n ((q 0 (n+1)-1)⁻¹) = coeff n (((1-T)*U 1)⁻¹) := by
  have h := (q_approx 0 (n+1) n (by omega)).sub (Agree.refl n (1:PS))
  rw [Q_zero] at h
  have hb : constantCoeff ((1-T)*U 1)=1 := by simp [Tconst,u_const (by decide : (1:ℕ)≠0)]
  have ha : constantCoeff (q 0 (n+1)-1)=1 := by
    have e := h 0 (Nat.zero_le _)
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,hb] using e
  exact (h.inv (by simp [ha]) (by simp [hb])) n le_rfl

private noncomputable def evenProd (n : ℕ) : PS :=
  ∏ i ∈ Finset.range n, (1-T^(2*(i+1)))

private noncomputable def oddProd (n : ℕ) : PS :=
  ∏ i ∈ Finset.range n, (1-T^(2*i+1))

private lemma even_step (n : ℕ) : evenProd (n+1)=evenProd n*(1-T^(2*(n+1))) := Finset.prod_range_succ _ _
private lemma odd_step (n : ℕ) : oddProd (n+1)=oddProd n*(1-T^(2*n+1)) := Finset.prod_range_succ _ _

private lemma fac_plus (n : ℕ) : fac n*plus n=evenProd n := by
  unfold fac plus evenProd
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm 2 (i+1),pow_mul]
  ring

private lemma fac_split (n : ℕ) : fac (2*n)=evenProd n*oddProd n := by
  induction n with
  | zero => simp [fac,evenProd,oddProd]
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega,fac_step,fac_step,ih,even_step,odd_step]
    rw [show 2*n+1+1=2*(n+1) by omega]
    ring

private lemma even_const (n : ℕ) : constantCoeff (evenProd n)=1 := by
  have h : ∀ i : ℕ, 2*(i+1)≠0 := by omega
  simp [evenProd,map_prod,Tconst,h]

private lemma gauss_cancel (n N : ℕ) (hN : 2*n+2≤ N) : Agree n (U 1*oddProd N) (evenProd N) := by
  have h := ((u1_form n).trans (gauss_finite n N hN).symm).mul (Agree.refl n (oddProd N))
  have he : fac N*(plus N)^2*oddProd N=fac (2*N)*plus N := by
    calc
      _ = (fac N*plus N)*oddProd N*plus N := by ring
      _ = _ := by rw [fac_plus,←fac_split]
  rw [he] at h
  apply h.trans
  rw [←fac_plus]
  exact (poly_stable (by omega : n≤ N) (by omega : N≤2*N)).symm.mul (Agree.refl _ _)

private noncomputable def factor (k : ℕ) : PS :=
  if k=1 then 1 else if k%2=0 then (1-X^k)⁻¹ else 1+X^k

private noncomputable def product (n : ℕ) : PS :=
  ∏ i ∈ Finset.range n,factor (i+1)

private lemma product_step (n : ℕ) : product (n+1)=product n*factor (n+1) := Finset.prod_range_succ _ _

private lemma factor_even (n : ℕ) : factor (2*n)=(1-X^(2*n))⁻¹ := by
  simp [factor,show 2*n≠1 by omega,show (2*n)%2=0 by omega]

private lemma factor_odd {n : ℕ} (h : 0< n) : factor (2*n+1)=1+X^(2*n+1) := by
  rw [factor,if_neg (by have := h; omega : 2*n+1≠1),if_neg (by omega : (2*n+1)%2≠0)]

private lemma T_even (n : ℕ) : T^(2*n)=(X:PS)^(2*n) := by
  rw [pow_mul,pow_mul]
  simp [T]

private lemma T_odd (n : ℕ) : T^(2*n+1)=-((X:PS)^(2*n+1)) := by
  rw [pow_succ,pow_succ,T_even,T]
  ring

private lemma Xsub_const {k : ℕ} (hk : k≠0) : constantCoeff ((1:PS)-X^k)=1 := by
  simp [hk]

private lemma product_balance (n : ℕ) (hn : 0< n) :
    evenProd n*product (2*n)*(1-T)=oddProd n := by
  obtain ⟨n,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  clear hn
  induction n with
  | zero =>
    change evenProd 1 * product 2 * (1-T)=oddProd 1
    have e1 : evenProd 1 = 1-(X:PS)^2 := by
      simpa [evenProd] using congrArg ((1:PS)-·) (T_even 1)
    have e2 : oddProd 1=1-T := by simp [oddProd]
    have e3 : product 2=(1-(X:PS)^2)⁻¹ := by
      rw [show (2:ℕ)=1+1 by decide,product_step]
      simp [product,factor]
    rw [e1,e2,e3,PowerSeries.mul_inv_cancel _ (by simp),one_mul]
  | succ n ih =>
    rw [show 2*(n+1+1)=(2*(n+1)+1)+1 by omega,product_step,product_step,
      show 2*(n+1)+1+1=2*(n+2) by omega,
      factor_even (n+2),factor_odd (by omega : 0< n+1),
      even_step,odd_step,T_even,T_odd]
    have e : (1-(X:PS)^(2*(n+2)))*(1-X^(2*(n+2)))⁻¹=1 :=
      PowerSeries.mul_inv_cancel _ (by simp [Xsub_const (by omega : 2*(n+2)≠0)])
    calc
      _ = (evenProd (n+1)*product (2*(n+1))*(1-T))*
          ((1-X^(2*(n+2)))*(1-X^(2*(n+2)))⁻¹)*(1+X^(2*(n+1)+1)) := by ring
      _ = _ := by rw [ih,e,mul_one,sub_neg_eq_add]

private lemma approx_product (n N : ℕ) (hN : 2*n+2≤ N) :
    Agree n (product (2*N)) (((1-T)*U 1)⁻¹) := by
  have h := gauss_cancel n N hN
  rw [←product_balance N (by omega)] at h
  have e : U 1*(evenProd N*product (2*N)*(1-T)) =
      evenProd N*(((1-T)*U 1)*product (2*N)) := by ring
  rw [e] at h
  have hh := (Agree.refl n (evenProd N)⁻¹).mul h
  rw [←mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [even_const]),one_mul] at hh
  have hb : constantCoeff ((1-T)*U 1)=1 := by simp [Tconst,u_const (by decide : (1:ℕ)≠0)]
  have hh' := (Agree.refl n (((1-T)*U 1)⁻¹)).mul hh
  rw [←mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hb]),one_mul,mul_one] at hh'
  exact hh'

private noncomputable def geometric (k : ℕ) : PS :=
  PowerSeries.mk fun j => if k∣j then 1 else 0

private lemma geometric_inv {k : ℕ} (hk : 0< k) :
    (1-(X:PS)^k)⁻¹=geometric k := by
  apply cancel_inv (by simp [Xsub_const (by omega : k≠0)])
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_one,geometric,PowerSeries.coeff_mk]
  by_cases h : k≤ n
  · have e : k∣n-k ↔ k∣n := by
      constructor
      · intro hh
        simpa only [Nat.sub_add_cancel h] using Nat.dvd_add hh (dvd_refl k)
      · intro hh
        exact Nat.dvd_sub hh (dvd_refl _)
    rw [if_pos h]
    simp only [e,if_neg (by omega : n≠0),sub_self]
  · rw [if_neg h,sub_zero]
    by_cases h' : n=0
    · simp [h']
    · have hn : ¬k∣n := fun hd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero h') hd)
      simp [hn,h']

private lemma coeff_geometric (n k : ℕ) (hk : 0< k) (f : PS) :
    coeff n ((1-X^k)⁻¹*f) =
      ∑ i ∈ Finset.range (n/k+1), coeff (n-i*k) f := by
  rw [geometric_inv hk,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geometric,PowerSeries.coeff_mk,ite_mul,one_mul,zero_mul]
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => i*k)
  · intro i hi
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mp h)),dvd_mul_left k i⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hk h
  · intro j hj
    obtain ⟨hj,⟨i,eq⟩⟩ := Finset.mem_filter.mp hj
    have eq' : i*k=j := by rw [eq,mul_comm]
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ⟨i,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr ?_)),eq'⟩
    exact eq' ▸ h
  · intro _ _
    rfl

private lemma ways_product (k n : ℕ) : (ways k n:ℚ)=coeff n (product k) := by
  induction k generalizing n with
  | zero =>
    simp [ways,product,PowerSeries.coeff_one]
  | succ k ih =>
    rw [ways,product_step,mul_comm (product k),factor]
    by_cases e : k+1=1
    · rw [if_pos e,if_pos e,one_mul,ih]
    · rw [if_neg e,if_neg e]
      by_cases v : (k+1)%2=0
      · rw [if_pos v,if_pos v,coeff_geometric _ _ (by omega)]
        simp only [Nat.cast_sum,ih]
      · rw [if_neg v,if_neg v,add_mul,one_mul,map_add,PowerSeries.coeff_X_pow_mul',Nat.cast_add,ih]
        split <;> simp [ih]

private lemma ways_stable (n k : ℕ) (h : n≤ k) : ways k n=ways n n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,ways]
    by_cases h₁ : n+j+1=1
    · rw [if_pos h₁,ih]
    · rw [if_neg h₁]
      split
      · rw [Nat.div_eq_of_lt (by omega),Nat.zero_add,Finset.sum_range_one,zero_mul,Nat.sub_zero]
        exact ih
      · rw [if_neg (by omega : ¬n+j+1≤ n),Nat.add_zero,ih]

end OMA.ContinuedFraction

open OMA.ContinuedFraction OMA.S_oeis_a059777 in
theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main := by
  intro n
  let N := 2*n+2
  have h : n≤2*N := by dsimp [N]; omega
  rw [a,←ways_stable n (2*N) h,ways_product]
  exact ((approx_product n N le_rfl) n le_rfl).trans (cf_coeff n).symm
