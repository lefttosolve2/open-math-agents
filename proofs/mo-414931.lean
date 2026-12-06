import OMAStatements.S_mo_414931

/-!
Write e(u) for the additive character of the prime field. Differencing a
quadratic phase turns it into a linear character. Orthogonality therefore
gives square-root cancellation for every nonconstant quadratic mode with
nonzero quadratic coefficient, uniformly in its linear coefficient.

The four values at x, x+r, x+2r, x+3r have third finite difference zero.
For the Fourier modes on these four square values, this accounts for the
entire kernel. Every other mode has mean of norm at most 1/√p. The interval
indicator has Fourier coefficient sum in absolute value at most 3+2 log p,
by the geometric-sum formula and a chord estimate on the unit circle.

In the resulting flat model, the count is the number of integer quadruples
in a box of side 3m satisfying u+3w=3v+z. When 12m≤p there is no wraparound
in that equation. Separate by the difference v-w and sum the resulting
products of two interval lengths. This gives exactly 8m³+m.
-/
section
namespace OMA.S_mo_414931
noncomputable section
open Finset Complex
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

lemma phase_add (x y : ZMod p) : phase (x+y)=phase x*phase y :=
  AddChar.map_add_eq_mul _ _ _

lemma phase_norm (x : ZMod p) : ‖phase x‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle x)

lemma phase_conj (x : ZMod p) : conj (phase x)=phase (-x) := by
  apply mul_left_cancel₀ (show phase x≠0 from norm_ne_zero_iff.mp (by rw [phase_norm];norm_num))
  rw [Complex.mul_conj,← phase_add,add_neg_cancel,Complex.normSq_eq_norm_sq,phase_norm]
  simp [phase]

lemma phase_orth (a : ZMod p) :
    (∑ x : ZMod p, phase (a*x)) = if a=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h,phase,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

lemma correlation (f : ZMod p → ℂ) :
    (∑ x, f x) * conj (∑ x, f x) = ∑ h, ∑ x, f (h+x)*conj (f x) := by
  rw [map_sum,Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  exact (Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)).symm

lemma quadratic_norm {a : ZMod p} (ha : a ≠ 0) (hp : p≠2) (b : ZMod p) :
    ‖∑ x : ZMod p, phase (a*x^2+b*x)‖ = Real.sqrt p := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp dv)
  let f := fun x : ZMod p => phase (a*x^2+b*x)
  have inner (h : ZMod p) : (∑ x, f (h+x)*conj (f x)) =
      if h=0 then (p:ℂ) else 0 := by
    have term (x : ZMod p) : f (h+x)*conj (f x)=phase (a*h^2+b*h)*phase ((2*a*h)*x) := by
      dsimp [f];rw [phase_conj,← phase_add,← phase_add];congr 1;ring
    simp_rw [term]
    rw [← Finset.mul_sum,phase_orth]
    by_cases hv : h=0
    · simp [hv,phase]
    · simp [hv,two,ha]
  have z := correlation f
  simp_rw [inner] at z
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Complex.mul_conj] at z
  have r : ‖∑ x, f x‖^2=(p:ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast z
  rw [← r,Real.sqrt_sq (norm_nonneg _)]
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Finset Complex
variable {p : ℕ} [Fact p.Prime]

lemma two_ne (hp : p ≠ 2) : (2:ZMod p)≠0 := by
  intro h
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff ..).mp h))

def planeSum (a b c : ZMod p) : ℂ :=
  ∑ r, ∑ x, phase (a*x^2+b*r*x+c*r^2)

lemma planeSum_swap (a b c : ZMod p) : planeSum a b c=planeSum c b a := by
  unfold planeSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro r _
  congr 1;ring

lemma planeSum_nonzero_first {a : ZMod p} (ha : a≠0) (hp : p≠2) (b c : ZMod p) :
    ‖planeSum a b c‖ ≤ (p:ℝ)*Real.sqrt p := by
  unfold planeSum
  calc
    _ ≤ ∑ r : ZMod p, ‖∑ x : ZMod p, phase (a*x^2+b*r*x+c*r^2)‖ := norm_sum_le ..
    _ = ∑ _r : ZMod p, Real.sqrt p := by
      apply Finset.sum_congr rfl;intro r _
      simp_rw [phase_add (a*_^2+b*r*_) (c*r^2)]
      rw [← Finset.sum_mul,norm_mul,phase_norm,mul_one]
      exact quadratic_norm ha hp (b*r)
    _ = _ := by simp [ZMod.card]

lemma planeSum_bound (hp : p≠2) {a b c : ZMod p} (h : a≠0 ∨ b≠0 ∨ c≠0) :
    ‖planeSum a b c‖ ≤ (p:ℝ)*Real.sqrt p := by
  by_cases ha : a=0
  · by_cases hc : c=0
    · have hb : b≠0 := by tauto
      subst a;subst c
      simp only [planeSum,zero_mul,zero_add,add_zero,phase_orth,mul_eq_zero,hb,false_or]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Complex.norm_natCast]
      have h₁ : (1:ℝ) ≤ Real.sqrt p := by
        apply Real.one_le_sqrt.mpr
        exact_mod_cast (Fact.out : p.Prime).one_le
      exact le_mul_of_one_le_right (by positivity) h₁
    · rw [planeSum_swap];exact planeSum_nonzero_first hc hp _ _
  · exact planeSum_nonzero_first ha hp _ _

/-- Average of a character evaluated at the four square values of one progression. -/
def squareMode (k l m t : ZMod p) : ℂ :=
  (∑ r : ZMod p, ∑ x : ZMod p,
    phase (k*x^2+l*(x+r)^2+m*(x+2*r)^2+t*(x+3*r)^2)) / (p:ℂ)^2

abbrev compatible (k l m t : ZMod p) : Prop := k+t=0 ∧ l-3*t=0 ∧ m+3*t=0

lemma squareMode_formula (k l m t : ZMod p) : squareMode k l m t =
    planeSum (k+l+m+t) (2*l+4*m+6*t) (l+4*m+9*t) / (p:ℂ)^2 := by
  unfold squareMode planeSum;congr 1
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro x _
  congr 1;ring

lemma freq_kernel (hp : p≠2) (k l m t : ZMod p) :
    compatible k l m t ↔ k+l+m+t=0 ∧ 2*l+4*m+6*t=0 ∧ l+4*m+9*t=0 := by
  unfold compatible
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linear_combination h₁+h₂+h₃,by linear_combination 2*h₂+4*h₃,
      by linear_combination h₂+4*h₃⟩
  · rintro ⟨ha,hb,hc⟩
    have hfour : (4:ZMod p)≠0 := by simpa only [show (4:ZMod p)=2*2 by ring] using mul_ne_zero (two_ne hp) (two_ne hp)
    have hm : m+3*t=0 := (mul_eq_zero.mp (show 4*(m+3*t)=0 by linear_combination 2*hc-hb)).resolve_left hfour
    have hl : l-3*t=0 := (mul_eq_zero.mp (show 2*(l-3*t)=0 by linear_combination hb-4*hm)).resolve_left (two_ne hp)
    exact ⟨by linear_combination ha-hm-hl,hl,hm⟩

lemma mode_bound (hp : p≠2) (k l m t : ZMod p) :
    ‖squareMode k l m t - (if compatible k l m t then 1 else 0)‖ ≤ (Real.sqrt p)⁻¹ := by
  classical
  rw [squareMode_formula]
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have pc : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  split_ifs with h
  · obtain ⟨ha,hb,hc⟩ := (freq_kernel hp ..).mp h
    rw [ha,hb,hc];simp [planeSum,phase,ZMod.card,pow_two,pc]
  · have hn := mt (freq_kernel hp ..).mpr h
    push_neg at hn
    have h' : k+l+m+t≠0 ∨ 2*l+4*m+6*t≠0 ∨ l+4*m+9*t≠0 := by tauto
    rw [sub_zero,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    calc _ ≤ _ := planeSum_bound hp h'
         _ = _ := by
           have hs := Real.sq_sqrt pp.le
           field_simp [ne_of_gt (Real.sqrt_pos.mpr pp)]
           nlinarith [congrArg (fun u : ℝ => u*(p:ℝ)) hs]
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Finset Complex
variable {p : ℕ} [Fact p.Prime]
abbrev Four (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p
abbrev Three (p : ℕ) := ZMod p × ZMod p × ZMod p

def expand (a : ZMod p→ℂ) (x : ZMod p) : ℂ := ∑ k, a k*phase (k*x)

def dot4 (k y : Four p) : ZMod p :=
  k.1*y.1+k.2.1*y.2.1+k.2.2.1*y.2.2.1+k.2.2.2*y.2.2.2

def prod4 {α : Type*} [Mul α] (a : ZMod p → α) (v : Four p) : α :=
  a v.1*a v.2.1*a v.2.2.1*a v.2.2.2

def qPoint (v : ZMod p × ZMod p) : Four p :=
  (v.2^2,(v.2+v.1)^2,(v.2+2*v.1)^2,(v.2+3*v.1)^2)

def flatPoint (y : Three p) : Four p := (y.1,y.2.1,y.2.2,y.1-3*y.2.1+3*y.2.2)

lemma separable_pair {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (f : ι→R) (g : κ→R) : (∑ z : ι×κ, f z.1 * g z.2) = (∑ x, f x)*(∑ y, g y) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma separable_four {R : Type*} [CommSemiring R] (f g h j : ZMod p→R) :
    (∑ z : Four p, f z.1*(g z.2.1*(h z.2.2.1*j z.2.2.2))) =
    (∑ x,f x)*((∑ x,g x)*((∑ x,h x)*(∑ x,j x))) := by
  rw [separable_pair f (fun u : Three p => g u.1*(h u.2.1*j u.2.2)),
      separable_pair g (fun u : ZMod p × ZMod p => h u.1*j u.2),separable_pair h j]

lemma expand_prod (a : ZMod p→ℂ) (y : Four p) :
    prod4 (expand a) y = ∑ k : Four p, prod4 a k * phase (dot4 k y) := by
  simp only [prod4,expand,mul_assoc]
  rw [← separable_four]
  apply Finset.sum_congr rfl; intro i _
  simp only [dot4, phase_add];ring

lemma eval_modes {ι : Type*} [Fintype ι] (point : ι → Four p) (a : ZMod p→ℂ) :
    mean (fun v => prod4 (expand a) (point v)) =
      ∑ k : Four p, prod4 a k * mean (fun v => phase (dot4 k (point v))) := by
  unfold mean
  simp_rw [expand_prod]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl;intro k _
  rw [← Finset.mul_sum,mul_div_assoc]

lemma qPoint_mode (k : Four p) :
    mean (fun v => phase (dot4 k (qPoint v))) = squareMode k.1 k.2.1 k.2.2.1 k.2.2.2 := by
  simp only [mean,squareMode,Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,
    Nat.cast_mul,pow_two,qPoint,dot4]

lemma flatPoint_mode (k : Four p) :
    mean (fun v => phase (dot4 k (flatPoint v))) =
      if compatible k.1 k.2.1 k.2.2.1 k.2.2.2 then 1 else 0 := by
  classical
  rcases k with ⟨k,l,m,t⟩
  have term (x y z : ZMod p) : dot4 (k,l,m,t) (flatPoint (x,y,z)) =
      (k+t)*x+(l-3*t)*y+(m+3*t)*z := by unfold dot4 flatPoint;dsimp;ring
  simp only [mean,Fintype.sum_prod_type,term,phase_add,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  simp_rw [← Finset.mul_sum,phase_orth,← mul_assoc,← Finset.sum_mul,← Finset.mul_sum,phase_orth,
    ← Finset.sum_mul,phase_orth]
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  by_cases hk : k+t=0 <;> by_cases hl : l-3*t=0 <;> by_cases hm : m+3*t=0 <;>
    simp [compatible,hk,hl,hm,hp,mul_assoc]

lemma norm_prod4_sum (a : ZMod p→ℂ) :
    (∑ k : Four p, ‖prod4 a k‖) = (∑ j : ZMod p, ‖a j‖)^4 := by
  simp only [prod4,norm_mul,mul_assoc]
  rw [separable_four (fun j => ‖a j‖) (fun j => ‖a j‖) (fun j => ‖a j‖) (fun j => ‖a j‖)]
  ring

/-- Polynomial quadratic samples and the flat three-coordinate model give nearly the
same mean for any four functions obtained from the same Fourier coefficients. -/
theorem comparison (hp : p≠2) (a : ZMod p→ℂ) :
    ‖mean (fun v => prod4 (expand a) (qPoint v)) -
      mean (fun v => prod4 (expand a) (flatPoint v))‖ ≤
      (∑ j : ZMod p, ‖a j‖)^4 * (Real.sqrt p)⁻¹ := by
  rw [eval_modes,eval_modes,← Finset.sum_sub_distrib]
  simp_rw [qPoint_mode,flatPoint_mode,← mul_sub]
  calc
    _ ≤ ∑ k : Four p, ‖prod4 a k * (squareMode k.1 k.2.1 k.2.2.1 k.2.2.2 -
        (if compatible k.1 k.2.1 k.2.2.1 k.2.2.2 then 1 else 0))‖ := norm_sum_le ..
    _ ≤ ∑ k : Four p, ‖prod4 a k‖ * (Real.sqrt p)⁻¹ := by
      apply Finset.sum_le_sum;intro k _
      rw [norm_mul];exact mul_le_mul_of_nonneg_left (mode_bound hp ..) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,norm_prod4_sum]
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Finset Complex
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

def window (k : ℕ) (x : ZMod p) : ℂ := if x.val < k then 1 else 0

def raw (k : ℕ) (x : ZMod p) : ℂ :=
  ∑ i ∈ range k, phase ((i:ZMod p)*x)

def coeff (k : ℕ) (x : ZMod p) : ℂ := raw k (-x)/(p:ℂ)

lemma raw_conj (k : ℕ) (x : ZMod p) : raw k (-x) = conj (raw k x) := by
  unfold raw;rw [map_sum];simp_rw [mul_neg,phase_conj]

lemma raw_zero (k : ℕ) : raw k (0:ZMod p)=(k:ℂ) := by simp [raw,phase]

lemma expand_window {k : ℕ} (hk : k≤p) (x : ZMod p) : expand (coeff k) x = window k x := by
  have pc : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold expand coeff raw
  simp only [div_mul_eq_mul_div,Finset.sum_mul,← phase_add,← Finset.sum_div]
  rw [Finset.sum_comm]
  have ort (i : ℕ) : (∑ y : ZMod p, phase ((i:ZMod p)* -y+y*x)) =
      if x=(i:ZMod p) then (p:ℂ) else 0 := by
    simp_rw [show ∀ y : ZMod p,(i:ZMod p)* -y+y*x=(x-i)*y by intro y;ring]
    rw [phase_orth];simp [sub_eq_zero]
  simp_rw [ort]
  have ident (i : ℕ) (hi : i∈range k) : x=(i:ZMod p) ↔ i=x.val := by
    have hip : i<p := lt_of_lt_of_le (mem_range.mp hi) hk
    constructor
    · rintro rfl;exact (ZMod.val_natCast_of_lt hip).symm
    · rintro rfl;exact (ZMod.natCast_zmod_val x).symm
  have eqs : (∑ i ∈ range k, if x=(i:ZMod p) then (p:ℂ) else 0) =
      ∑ i ∈ range k, if i=x.val then (p:ℂ) else 0 := by
    apply Finset.sum_congr rfl;intro i hi;simp only [ident i hi]
  rw [eqs]
  by_cases hx : x.val<k <;> simp [window,hx,pc]

lemma chord_lower (x : ZMod p) (hx : 2*x.val≤p) :
    4*(x.val:ℝ)/(p:ℝ) ≤ ‖phase x-1‖ := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let θ : ℝ := 2*Real.pi*(x.val:ℝ)/p
  have arg : phase x = Complex.exp (I*(θ:ℂ)) := by
    have z := ZMod.stdAddChar_coe (N:=p) (x.val:ℤ)
    push_cast at z
    rw [ZMod.natCast_zmod_val] at z
    rw [show phase x=ZMod.stdAddChar x by rfl,z];congr 1;dsimp [θ];push_cast;ring
  rw [arg,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hθ : 0≤θ/2 := by dsimp [θ];positivity
  have hπ : θ/2≤Real.pi/2 := by
    dsimp [θ];apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ pp];have h' : (2:ℝ)*x.val≤p := by exact_mod_cast hx
    nlinarith [mul_le_mul_of_nonneg_right h' Real.pi_pos.le]
  have hs := Real.mul_le_sin hθ hπ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])))]
  have eqn : 4*(x.val:ℝ)/p = 2*(2/Real.pi*(θ/2)) := by dsimp [θ];field_simp [Real.pi_ne_zero,pp.ne'];ring
  linarith [eqn]

lemma raw_geom (k : ℕ) (x : ZMod p) : ‖raw k x‖*‖phase x-1‖ ≤ 2 := by
  have term (i : ℕ) : phase ((i:ZMod p)*x)=phase x^i := by
    rw [← nsmul_eq_mul];exact AddChar.map_nsmul_eq_pow _ _ _
  rw [← norm_mul,raw];simp_rw [term];rw [geom_sum_mul]
  calc ‖phase x ^ k - 1‖ ≤ ‖phase x ^ k‖+‖(1:ℂ)‖ := norm_sub_le .. 
       _ = _ := by norm_num [norm_pow,phase_norm]

lemma coeff_low (k : ℕ) {x : ZMod p} (hn : x≠0) (hx : 2*x.val≤p) :
    ‖coeff k x‖ ≤ (x.val:ℝ)⁻¹ := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hv : 0<(x.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hn)
  have h := le_trans (mul_le_mul_of_nonneg_left (chord_lower x hx) (norm_nonneg (raw k x))) (raw_geom k x)
  rw [coeff,raw_conj,norm_div,Complex.norm_conj,Complex.norm_natCast,div_le_iff₀ pp,← div_eq_inv_mul,(le_div_iff₀ hv)]
  have hh := (div_le_iff₀ pp).mp (show ‖raw k x‖*(4*x.val)/p≤2 by simpa only [mul_div_assoc] using h)
  nlinarith [mul_nonneg (norm_nonneg (raw k x)) hv.le]

lemma coeff_major {k : ℕ} (hk : k≤p) (x : ZMod p) :
    ‖coeff k x‖ ≤ (if x=0 then 1 else 0)+(x.val:ℝ)⁻¹+((-x).val:ℝ)⁻¹ := by
  by_cases hz : x=0
  · subst x;simp [coeff,raw_zero,div_le_one (show 0<(p:ℝ) by exact_mod_cast (Fact.out : p.Prime).pos),hk]
  · rw [if_neg hz,zero_add]
    by_cases hx : 2*x.val≤p
    · exact (coeff_low k hz hx).trans (le_add_of_nonneg_right (by positivity))
    · have hn : 2*(-x).val≤p := by rw [ZMod.neg_val,if_neg hz];have := x.val_lt;omega
      have hh := coeff_low k (neg_ne_zero.mpr hz) hn
      have hc : ‖coeff k (-x)‖ = ‖coeff k x‖ := by simp [coeff,raw_conj,norm_div]
      rw [hc] at hh
      exact hh.trans (le_add_of_nonneg_left (by positivity))

lemma sum_val (f : ℕ→ℝ) : (∑ x : ZMod p, f x.val) = ∑ i ∈ range p, f i := by
  apply Finset.sum_bij (fun x _ => x.val)
  · intro x _;exact mem_range.mpr x.val_lt
  · intro x _ y _ h;simpa only [ZMod.natCast_zmod_val] using congrArg (fun i : ℕ => (i:ZMod p)) h
  · intro i hi;exact ⟨(i:ZMod p),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro _ _;rfl

lemma coeff_l1 {k : ℕ} (hk : k≤p) : (∑ x : ZMod p, ‖coeff k x‖) ≤ 3+2*Real.log p := by
  have hsum : (∑ x : ZMod p, (x.val:ℝ)⁻¹) ≤ 1+Real.log p := by
    rw [sum_val (fun i => (i:ℝ)⁻¹)]
    have hp' : (∑ i ∈ range (p+1), (i:ℝ)⁻¹) = (harmonic p : ℝ) := by
      rw [Finset.sum_range_succ',harmonic];push_cast;simp
    calc _ ≤ ∑ i ∈ range (p+1), (i:ℝ)⁻¹ := by rw [Finset.sum_range_succ];exact le_add_of_nonneg_right (by positivity)
         _ = _ := hp'
         _ ≤ _ := harmonic_le_one_add_log p
  have hneg : (∑ x : ZMod p, ((-x).val:ℝ)⁻¹) = ∑ x : ZMod p, (x.val:ℝ)⁻¹ :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ x : ZMod p, ((if x=0 then (1:ℝ) else 0)+(x.val:ℝ)⁻¹+((-x).val:ℝ)⁻¹) :=
      Finset.sum_le_sum (fun x _ => coeff_major hk x)
    _ ≤ _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,hneg];linarith
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
open Finset
abbrev NatQuad := ℕ × ℕ × ℕ × ℕ

def quadBox (k : ℕ) : Finset NatQuad :=
  (range k ×ˢ (range k ×ˢ (range k ×ˢ range k))).filter
    (fun z => z.1+3*z.2.2.1 = 3*z.2.1+z.2.2.2)

def halfBox (k : ℕ) : Finset NatQuad := (quadBox k).filter (fun z => z.2.2.1≤z.2.1)

def invertQuad (z : NatQuad) : NatQuad := (z.2.2.2,z.2.2.1,z.2.1,z.1)

def diagonalSlice (k d : ℕ) : Finset NatQuad :=
  (range (k-d) ×ˢ range (k-3*d)).image (fun z => (z.2+3*d,z.1+d,z.1,z.2))

lemma box_mem (k u v w z : ℕ) :
    (u,v,w,z)∈quadBox k ↔ u<k ∧ v<k ∧ w<k ∧ z<k ∧ u+3*w=3*v+z := by
  simp only [quadBox,mem_filter,mem_product,mem_range];tauto

lemma half_mem (k u v w z : ℕ) :
    (u,v,w,z)∈halfBox k ↔ (u,v,w,z)∈quadBox k ∧ w≤v := by simp [halfBox]

lemma slice_mem (k d u v w z : ℕ) :
    (u,v,w,z)∈diagonalSlice k d ↔ w<k-d ∧ z<k-3*d ∧ u=z+3*d ∧ v=w+d := by
  simp only [diagonalSlice,mem_image,mem_product,mem_range,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,hu,hv,rfl,rfl⟩;exact ⟨ha,hb,hu.symm,hv.symm⟩
  · rintro ⟨ha,hb,rfl,rfl⟩;exact ⟨w,z,⟨ha,hb⟩,rfl,rfl,rfl,rfl⟩

lemma slice_card (k d : ℕ) : (diagonalSlice k d).card=(k-d)*(k-3*d) := by
  rw [diagonalSlice,card_image_of_injective]
  · simp
  · intro a b h;exact Prod.ext (congrArg (fun v : NatQuad => v.2.2.1) h)
                              (congrArg (fun v : NatQuad => v.2.2.2) h)

lemma half_as_slices (k : ℕ) : halfBox k=(range k).biUnion (diagonalSlice k) := by
  ext ⟨u,v,w,z⟩
  simp only [half_mem,box_mem,mem_biUnion,mem_range,slice_mem]
  constructor
  · rintro ⟨⟨hu,hv,hw,hz,eqv⟩,hl⟩
    exact ⟨v-w,by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨d,hd,hw,hz,rfl,rfl⟩
    exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩

lemma half_card (k : ℕ) : (halfBox k).card = ∑ d ∈ range k, (k-d)*(k-3*d) := by
  rw [half_as_slices,card_biUnion]
  · simp only [slice_card]
  · intro i _ j _ hij;apply Finset.disjoint_left.mpr
    rintro ⟨u,v,w,z⟩ ha hb
    have hi := (slice_mem ..).mp ha;have hj := (slice_mem ..).mp hb;omega

lemma reverse_half_mem (k u v w z : ℕ) :
    (u,v,w,z)∈(halfBox k).image invertQuad ↔ (u,v,w,z)∈quadBox k ∧ v≤w := by
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,hm,hq⟩
    change (d,c,b,a)=(u,v,w,z) at hq
    simp only [Prod.mk.injEq] at hq
    rcases hq with ⟨rfl,rfl,rfl,rfl⟩
    rcases (half_mem ..).mp hm with ⟨hm,hv⟩
    rcases (box_mem ..).mp hm with ⟨ha,hb,hc,hd,he⟩
    exact ⟨(box_mem ..).mpr ⟨hd,hc,hb,ha,by omega⟩,hv⟩
  · rintro ⟨hm,hv⟩;rcases (box_mem ..).mp hm with ⟨hu,hv',hw,hz,he⟩
    exact ⟨(z,w,v,u),(half_mem ..).mpr ⟨(box_mem ..).mpr ⟨hz,hw,hv',hu,by omega⟩,hv⟩,rfl⟩

lemma box_double (k : ℕ) : (quadBox k).card+k^2 = 2*(halfBox k).card := by
  have cu : halfBox k ∪ (halfBox k).image invertQuad=quadBox k := by
    ext ⟨u,v,w,z⟩;rw [mem_union,half_mem,reverse_half_mem];have := le_total w v;tauto
  have ci : halfBox k ∩ (halfBox k).image invertQuad=diagonalSlice k 0 := by
    ext ⟨u,v,w,z⟩;rw [mem_inter,half_mem,reverse_half_mem,box_mem,slice_mem];omega
  have h := card_union_add_card_inter (halfBox k) ((halfBox k).image invertQuad)
  rw [cu,ci,slice_card,card_image_of_injective] at h
  · simpa [two_mul,pow_two] using h
  · intro a b eqv;exact congrArg invertQuad eqv

lemma half_card_three (m : ℕ) : 2*(halfBox (3*m)).card=8*m^3+9*m^2+m := by
  rw [half_card]
  have support : (∑ d ∈ range (3*m), (3*m-d)*(3*m-3*d)) =
      ∑ d ∈ range m, (3*m-d)*(3*m-3*d) := by
    symm;apply sum_subset (range_mono (by omega))
    intro i _ hi;simp only [mem_range] at hi
    rw [show 3*m-3*i=0 by omega,mul_zero]
  rw [support]
  have poly (n : ℕ) (hn : n ≤ m) :
      2*(∑ d ∈ range n, (3*(m:ℤ)-d)*(3*(m:ℤ)-3*d)) =
        18*(m:ℤ)^2*n-12*(m:ℤ)*n*((n:ℤ)-1)+(n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (by omega)
      rw [sum_range_succ,mul_add,ih];push_cast;ring
  have h := poly m (by omega)
  zify
  push_cast
  have eqs : (∑ i ∈ range m, ((3*m-i:ℕ):ℤ)*((3*m-3*i:ℕ):ℤ)) =
      ∑ i ∈ range m, (3*(m:ℤ)-i)*(3*(m:ℤ)-3*i) := by
    apply sum_congr rfl;intro i hi;have := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i≤3*m),Nat.cast_sub (by omega : 3*i≤3*m)];push_cast;rfl
  rw [eqs];nlinarith [h]

theorem box_card_exact (m : ℕ) : (quadBox (3*m)).card=8*m^3+m := by
  have h := box_double (3*m)
  rw [half_card_three] at h
  nlinarith
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Finset Complex
variable {p : ℕ} [Fact p.Prime]

def flatGood (p k : ℕ) [Fact p.Prime] : Finset (Three p) :=
  univ.filter fun y => y.1.val<k ∧ y.2.1.val<k ∧ y.2.2.val<k ∧
      (y.1-3*y.2.1+3*y.2.2).val<k

lemma indicator_product (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    (if a then (1:ℂ) else 0)*(if b then 1 else 0)*(if c then 1 else 0)*(if d then 1 else 0) =
      if a ∧ b ∧ c ∧ d then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha,hb,hc,hd]

lemma qmean (k : ℕ) : mean (fun v : ZMod p × ZMod p => prod4 (window k) (qPoint v)) =
    ((progressions (squareSet p k)).card:ℂ)/(p:ℂ)^2 := by
  unfold mean;congr 1
  · rw [progressions,← Finset.sum_boole];apply sum_congr rfl;intro v _
    simp only [progressions,squareSet,mem_filter,mem_univ,true_and,qPoint,prod4,window]
    exact indicator_product ..
  · simp [ZMod.card,pow_two]

lemma fmean (k : ℕ) : mean (fun v : Three p => prod4 (window k) (flatPoint v)) =
    ((flatGood p k).card:ℂ)/(p:ℂ)^3 := by
  unfold mean;congr 1
  · rw [flatGood,← Finset.sum_boole];apply sum_congr rfl;intro v _
    simp only [flatGood,mem_filter,mem_univ,true_and,flatPoint,prod4,window]
    exact indicator_product ..
  · simp [Three,ZMod.card,pow_succ,mul_assoc]

lemma flat_count {k : ℕ} (hk : 4*k≤p) : (flatGood p k).card=(quadBox k).card := by
  let lift : Three p → NatQuad := fun v =>
    (v.1.val,v.2.1.val,v.2.2.val,(v.1-3*v.2.1+3*v.2.2).val)
  let drop : NatQuad → Three p := fun q => ((q.1:ZMod p),(q.2.1:ZMod p),(q.2.2.1:ZMod p))
  have ucast (u v w z : ℕ) (he : u+3*w=3*v+z) :
      (u:ZMod p)-3*(v:ZMod p)+3*(w:ZMod p)=(z:ZMod p) := by
    have h : (u:ZMod p)+3*w=3*v+z := by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod p)) he
    linear_combination h
  apply card_bij' (fun v _ => lift v) (fun q _ => drop q)
  · rintro ⟨u,v,w⟩ hm
    simp only [flatGood,mem_filter,mem_univ,true_and] at hm
    obtain ⟨hu,hv,hw,hz⟩ := hm
    let z := u-3*v+3*w
    change z.val<k at hz
    apply (box_mem k u.val v.val w.val z.val).mpr
    refine ⟨hu,hv,hw,hz,?_⟩
    have eqv : ((u.val+3*w.val:ℕ):ZMod p) = ((3*v.val+z.val:ℕ):ZMod p) := by
      push_cast;simp only [ZMod.natCast_zmod_val];dsimp [z];ring
    have hvv := congrArg ZMod.val eqv
    simpa only [ZMod.val_natCast_of_lt (show u.val+3*w.val<p by omega),
      ZMod.val_natCast_of_lt (show 3*v.val+z.val<p by omega)] using hvv
  · rintro ⟨u,v,w,z⟩ hm
    obtain ⟨hu,hv,hw,hz,he⟩ := (box_mem ..).mp hm
    simp only [drop,flatGood,mem_filter,mem_univ,true_and]
    rw [ucast u v w z he]
    simpa only [ZMod.val_natCast_of_lt (show u<p by omega),ZMod.val_natCast_of_lt (show v<p by omega),
      ZMod.val_natCast_of_lt (show w<p by omega),ZMod.val_natCast_of_lt (show z<p by omega)] using And.intro hu (And.intro hv (And.intro hw hz))
  · rintro ⟨u,v,w⟩ _;simp [lift,drop]
  · rintro ⟨u,v,w,z⟩ hm
    obtain ⟨hu,hv,hw,hz,he⟩ := (box_mem ..).mp hm
    dsimp [lift,drop]
    rw [ucast u v w z he]
    simp only [ZMod.val_natCast_of_lt (show u<p by omega),ZMod.val_natCast_of_lt (show v<p by omega),
      ZMod.val_natCast_of_lt (show w<p by omega),ZMod.val_natCast_of_lt (show z<p by omega)]

theorem count_error (hp : p≠2) {m : ℕ} (hm : 12*m≤p) :
    |((progressions (squareSet p (3*m))).card:ℝ)/(p:ℝ)^2 -
      (8*(m:ℝ)^3+m)/(p:ℝ)^3| ≤ (3+2*Real.log p)^4*(Real.sqrt p)⁻¹ := by
  have hk : 3*m≤p := by omega
  have eqf : expand (coeff (p:=p) (3*m))=window (3*m) := funext (expand_window hk)
  have h := comparison hp (coeff (3*m))
  rw [eqf,qmean,fmean,flat_count (by omega : 4*(3*m)≤p),box_card_exact] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (coeff_l1 (p:=p) hk) 4) (by positivity))
  have e : Complex.ofReal (((progressions (squareSet p (3*m))).card:ℝ)/(p:ℝ)^2 -
      (8*(m:ℝ)^3+m)/(p:ℝ)^3) = ((progressions (squareSet p (3*m))).card:ℂ)/(p:ℂ)^2 -
      ((8*m^3+m:ℕ):ℂ)/(p:ℂ)^3 := by push_cast <;> rfl
  rw [← e,Complex.norm_real,Real.norm_eq_abs] at h
  exact h
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Finset Complex
variable {p : ℕ} [Fact p.Prime]

def oneMode (a t : ZMod p) : ℂ := mean fun x => phase (a*x^2+t*x)

lemma oneMode_bound (hp : p≠2) (a t : ZMod p) :
    ‖oneMode a t - (if a=0 ∧ t=0 then 1 else 0)‖ ≤ (Real.sqrt p)⁻¹ := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have pc : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold oneMode mean;rw [ZMod.card]
  by_cases ha : a=0
  · subst a
    by_cases ht : t=0
    · simp [ht,phase,ZMod.card,pc]
    · simp [ht,phase_orth]
  · simp only [ha,false_and,if_false,sub_zero,norm_div,Complex.norm_natCast,
      quadratic_norm ha hp t]
    rw [div_le_iff₀ pp,← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr pp)]
    nlinarith [Real.sq_sqrt pp.le]

lemma fourier_modes {k : ℕ} (hk : k≤p) (t : ZMod p) :
    fourier (squareSet p k) t = ∑ a : ZMod p, coeff k a * oneMode a t := by
  have eqf (x : ZMod p) : (if x∈squareSet p k then phase (t*x) else 0) =
      expand (coeff k) (x^2) * phase (t*x) := by
    rw [expand_window hk];simp [squareSet,window]
  unfold fourier mean oneMode; simp_rw [eqf,expand,Finset.sum_mul,mul_assoc,← phase_add]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl;intro a _;rw [← Finset.mul_sum,mul_div_assoc];rfl

lemma fourier_error (hp : p≠2) {k : ℕ} (hk : k≤p) (t : ZMod p) :
    ‖fourier (squareSet p k) t - (if t=0 then (k:ℂ)/p else 0)‖ ≤
      (3+2*Real.log p)*(Real.sqrt p)⁻¹ := by
  have mainTerm : (∑ a : ZMod p, coeff k a*(if a=0 ∧ t=0 then 1 else 0)) =
      if t=0 then (k:ℂ)/p else 0 := by
    by_cases ht : t=0
    · simp [ht,mul_ite,coeff,raw_zero]
    · simp [ht]
  rw [fourier_modes hk,← mainTerm,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a : ZMod p, ‖coeff k a*(oneMode a t - (if a=0 ∧ t=0 then 1 else 0))‖ := norm_sum_le ..
    _ ≤ ∑ a : ZMod p, ‖coeff k a‖*(Real.sqrt p)⁻¹ := by
      apply Finset.sum_le_sum;intro a _
      rw [norm_mul];exact mul_le_mul_of_nonneg_left (oneMode_bound hp a t) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right (coeff_l1 hk) (by positivity)

lemma fourier_zero (A : Finset (ZMod p)) : fourier A 0 = (A.card:ℂ)/p := by
  simp [fourier,mean,phase,ZMod.card]

lemma density_error (hp : p≠2) {k : ℕ} (hk : k≤p) :
    |((squareSet p k).card:ℝ)/(p:ℝ)-(k:ℝ)/(p:ℝ)| ≤ (3+2*Real.log p)*(Real.sqrt p)⁻¹ := by
  have h := fourier_error hp hk 0
  rw [fourier_zero,if_pos rfl] at h
  have e : Complex.ofReal (((squareSet p k).card:ℝ)/(p:ℝ)-(k:ℝ)/(p:ℝ)) =
      ((squareSet p k).card:ℂ)/p-(k:ℂ)/p := by push_cast <;> rfl
  rw [← e,Complex.norm_real,Real.norm_eq_abs] at h
  exact h
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Filter Real
open scoped Topology

lemma width_small {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/4) (n : ℕ) : 12*width δ n ≤ n := by
  have h := Nat.floor_le (show 0≤δ*(n:ℝ)/3 by positivity)
  unfold width;exact_mod_cast (show (12:ℝ)*⌊δ*(n:ℝ)/3⌋₊ ≤ n by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ') (Nat.cast_nonneg (α:=ℝ) n)])

lemma width_ratio {δ : ℝ} (hd : 0≤δ) :
    Tendsto (fun n : ℕ => (width δ n:ℝ)/n) atTop (𝓝 (δ/3)) := by
  have lower : Tendsto (fun n : ℕ => δ/3-(n:ℝ)⁻¹) atTop (𝓝 (δ/3)) := by
    simpa using tendsto_const_nhds (x:=δ/3) |>.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h := Nat.lt_floor_add_one (δ*(n:ℝ)/3)
    unfold width;rw [le_div_iff₀ hn'];field_simp [hn'.ne'] at * <;> nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    unfold width;rw [div_le_iff₀ hn']
    have h := Nat.floor_le (show 0≤δ*(n:ℝ)/3 by positivity);linarith

lemma width_density {δ : ℝ} (hd : 0≤δ) :
    Tendsto (fun n : ℕ => ((3*width δ n:ℕ):ℝ)/n) atTop (𝓝 δ) := by
  convert (width_ratio hd).const_mul 3 using 1
  · ext n;push_cast;ring
  · ring

lemma width_volume {δ : ℝ} (hd : 0≤δ) :
    Tendsto (fun n : ℕ => (8*(width δ n:ℝ)^3+width δ n)/(n:ℝ)^3) atTop (𝓝 ((8/27)*δ^3)) := by
  have h := width_ratio hd
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
  convert ((h.pow 3).const_mul 8).add (h.mul (hinv.pow 2)) using 1
  · ext n;by_cases hz : (n:ℝ)=0
    · simp [hz]
    · field_simp [hz] <;> ring
  · ring

lemma fourier_rate (d : ℕ) :
    Tendsto (fun n : ℕ => (3+2*Real.log n)^d * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
  have core : Tendsto (fun n : ℕ => Real.log n ^ d / Real.sqrt n) atTop (𝓝 0) := by
    have r := (isLittleO_log_rpow_rpow_atTop (d:ℝ) (s:=1/2) (by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,Real.rpow_natCast,Real.sqrt_eq_rpow] using
      r.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have highlog : ∀ᶠ n : ℕ in atTop, 1≤Real.log n :=
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1)
  apply squeeze_zero'
  · filter_upwards [highlog] with n hn;positivity
  · filter_upwards [highlog] with n hn
    have h := pow_le_pow_left₀ (by linarith : 0≤3+2*Real.log n) (by linarith : 3+2*Real.log n≤5*Real.log n) d
    calc _ ≤ (5*Real.log n)^d*(Real.sqrt n)⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
         _ = (5:ℝ)^d * (Real.log n ^ d / Real.sqrt n) := by rw [mul_pow];ring
  · simpa using core.const_mul ((5:ℝ)^d)
end
end OMA.S_mo_414931
end

section
namespace OMA.S_mo_414931
noncomputable section
open Finset Filter
open scoped Topology

lemma near_limit {f : ℕ→ℝ} {a ε : ℝ} (hf : Tendsto f atTop (𝓝 a)) (he : ε>0) :
    ∀ᶠ n in atTop, |f n-a|<ε := by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hf ε he

theorem complete :
    ∀ δ : ℝ, 0<δ → δ<1/4 →
      δ^4 < (8/27)*δ^3 ∧
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ p ≥ N, ∀ hp : Nat.Prime p,
        @achieves p ⟨hp⟩ δ ε (@squareSet p (3*width δ p) ⟨hp⟩) := by
  intro δ hd hd'
  constructor
  · have h : δ<8/27 := by linarith
    calc δ^4 = δ*δ^3 := by ring
         _ < _ := mul_lt_mul_of_pos_right h (by positivity)
  intro ε he
  have small := half_pos he
  have nearDensity := near_limit (width_density hd.le) small
  have nearVolume := near_limit (width_volume hd.le) small
  have err₁ := near_limit (fourier_rate 1) small
  have err₄ := near_limit (fourier_rate 4) small
  apply Filter.eventually_atTop.mp
  filter_upwards [nearDensity,nearVolume,err₁,err₄,eventually_ge_atTop 3] with p hdens hvol h₁ h₄ hp3
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  let m := width δ p
  have hm : 12*m≤p := width_small hd.le hd'.le p
  have hk : 3*m≤p := by omega
  have hne : p≠2 := by omega
  change |((3*m:ℕ):ℝ)/p-δ|<ε/2 at hdens
  change |(8*(m:ℝ)^3+m)/(p:ℝ)^3-(8/27)*δ^3|<ε/2 at hvol
  simp only [sub_zero,pow_one] at h₁ h₄
  have e₁ : (3+2*Real.log p)*(Real.sqrt p)⁻¹<ε/2 := lt_of_le_of_lt (le_abs_self _) h₁
  have e₄ : (3+2*Real.log p)^4*(Real.sqrt p)⁻¹<ε/2 := lt_of_le_of_lt (le_abs_self _) h₄
  change achieves p δ ε (squareSet p (3*m))
  refine ⟨?_,?_,?_⟩
  · have h := density_error hne hk
    have a := abs_sub_le (((squareSet p (3*m)).card:ℝ)/p) (((3*m:ℕ):ℝ)/p) δ
    linarith
  · intro t ht
    have h := fourier_error hne hk t
    rw [if_neg ht,sub_zero] at h
    linarith
  · have h := count_error hne hm
    have a := abs_sub_le (((progressions (squareSet p (3*m))).card:ℝ)/(p:ℝ)^2)
      ((8*(m:ℝ)^3+m)/(p:ℝ)^3) ((8/27)*δ^3)
    linarith
end
end OMA.S_mo_414931
end

open OMA.S_mo_414931 in
theorem OMA.solution : type_of% @OMA.S_mo_414931.main := by
  refine ⟨complete, ?_⟩
  intro p hp hodd m hm
  letI : Fact p.Prime := ⟨hp⟩
  exact count_error hodd hm
