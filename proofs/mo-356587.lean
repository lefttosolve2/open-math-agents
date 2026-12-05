import OMAStatements.S_mo_356587

namespace Ancestry356587

open OMA.S_mo_356587

private noncomputable def rate (N : ℕ) : ℝ := (N:ℝ)⁻¹

private lemma rate_pos {N : ℕ} (hn : 0 < N) : 0 < rate N := inv_pos.mpr (by exact_mod_cast hn)

private lemma occupied_lin (N k : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    occupied N k (fun i => a*f i+b*g i) = a*occupied N k f+b*occupied N k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [occupied]
    rw [← ih]
    congr 1; funext i; ring

private lemma occupied_const (N k : ℕ) (a : ℝ) : occupied N k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [occupied,show (fun i : ℕ => (i:ℝ)/N*a+(1-(i:ℝ)/N)*a) = fun _ => a from
      funext fun i => by ring] using ih

private noncomputable def E (N k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun := occupied N k
  map_add' f g := by change occupied N k (fun i => f i+g i) = _; simpa using occupied_lin N k 1 1 f g
  map_smul' a f := by change occupied N k (fun i => a*f i) = a*_; simpa using occupied_lin N k a 0 f f

private lemma constE (N k : ℕ) (a : ℝ) : E N k (fun _ => a) = a := occupied_const _ _ _

private lemma combine (N k : ℕ) (a b c : ℝ) (f g : ℕ → ℝ) :
    E N k (fun i => a*f i+b*g i+c) = a*E N k f+b*E N k g+c := by
  change E N k ((a • f+b • g)+(fun _ => c))=_
  rw [map_add,map_add,map_smul,map_smul,constE]; rfl

private lemma E_one (N : ℕ) (f : ℕ → ℝ) : E N 1 f = f 1 := by simp [E,occupied]

private lemma monoE (N : ℕ) {k : ℕ} (hk : 1  ≤  k) (hn : k  ≤  N) {f g : ℕ → ℝ}
    (h : ∀ i, 1  ≤  i → i  ≤  k → f i  ≤  g i) : E N k f  ≤  E N k g := by
  induction k, hk using Nat.le_induction generalizing f g with
  | base => simpa only [E_one] using h 1 le_rfl le_rfl
  | succ k hk ih =>
    apply ih (by omega)
    intro i hi hik
    have Np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have p₀ : 0  ≤  (i:ℝ)/N := by positivity
    have p₁ : (i:ℝ)/N  ≤  1 := (div_le_one Np).mpr (by exact_mod_cast (show i ≤ N by omega))
    exact add_le_add (mul_le_mul_of_nonneg_left (h i hi (by omega)) p₀)
      (mul_le_mul_of_nonneg_left (h (i+1) (by omega) (by omega)) (sub_nonneg.mpr p₁))

private lemma eqE (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ N) {f g : ℕ → ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ k → f i=g i) : E N k f=E N k g :=
  le_antisymm (monoE N hk hn fun i hi hj => (h i hi hj).le)
    (monoE N hk hn fun i hi hj => (h i hi hj).ge)

private noncomputable def d (k i : ℕ) : ℝ := (k:ℝ)-i
private noncomputable def d₂ (k i : ℕ) : ℝ := d k i*(d k i-1)
private noncomputable def d₃ (k i : ℕ) : ℝ := d₂ k i*(d k i-2)
private noncomputable def m (N k : ℕ) := E N k (d k)
private noncomputable def b (N k : ℕ) := E N k (d₂ k)
private noncomputable def weight (f : ℕ → ℕ → ℝ) (N k : ℕ) := E N k (fun i => f k i/(i:ℝ))

private lemma nonneg₂ {k i : ℕ} (hi : i ≤ k) : 0  ≤  d₂ k i := by
  by_cases h : i=k
  · simp [h,d₂,d]
  · have hh : (i:ℝ)+1  ≤  k := by exact_mod_cast (show i+1 ≤ k by omega)
    dsimp [d₂,d]
    apply mul_nonneg <;> linarith

private lemma nonneg₃ {k i : ℕ} (hi : i ≤ k) : 0  ≤  d₃ k i := by
  by_cases h : i+2 ≤ k
  · have hh : (i:ℝ)+2 ≤ k := by exact_mod_cast h
    exact mul_nonneg (nonneg₂ hi) (by dsimp [d]; linarith)
  · obtain rfl | rfl : k=i ∨ k=i+1 := by omega
    · simp [d₃,d₂,d]
    · simp [d₃,d₂,d]

private lemma b_pos (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ N) : 0 ≤ b N k := by
  rw [← constE N k 0]
  exact monoE N hk hn fun i _ hj => nonneg₂ hj

private lemma m_step (N k : ℕ) : m N (k+1) = (1-rate N)*m N k + k*rate N := by
  change E N k (fun i => ((i:ℝ)/N)*d (k+1) i+(1-(i:ℝ)/N)*d (k+1) (i+1))=_
  calc _ = E N k (fun i => (1-rate N)*d k i+0*d k i+k*rate N) := by
             congr 1; funext i; simp only [d,rate,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]; ring
       _ = _ := by rw [combine]; simp [m]

private lemma b_step (N k : ℕ) : b N (k+1) = (1-2*rate N)*b N k+2*rate N*(k-1:ℝ)*m N k := by
  change E N k (fun i => ((i:ℝ)/N)*d₂ (k+1) i+(1-(i:ℝ)/N)*d₂ (k+1) (i+1))=_
  calc _ = E N k (fun i => (1-2*rate N)*d₂ k i+2*rate N*(k-1:ℝ)*d k i+0) := by
             congr 1; funext i; simp only [d₂,d,rate,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]; ring
       _ = _ := by rw [combine]; simp [m,b]

private noncomputable def A (k : ℝ) := k*(k-1)/2
private noncomputable def C (k : ℝ) := k*(k-1)*(k-2)/6
private noncomputable def Q (k : ℝ) := k*(k-1)*(k-2)*(k-3)/24
private noncomputable def B (k : ℝ) := 6*Q k+2*C k

private lemma Astep (k : ℝ) : A (k+1)=A k+k := by unfold A; ring
private lemma Cstep (k : ℝ) : C (k+1)=C k+A k := by unfold C A; ring
private lemma Qstep (k : ℝ) : Q (k+1)=Q k+C k := by unfold Q C; ring
private lemma Bstep (k : ℝ) : B (k+1)=B k+2*(k-1)*A k := by unfold B Q C A; ring

private lemma m_bounds (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ N) :
    let h := rate N
    m N k  ≤  A k*h ∧ A k*h-C k*h^2  ≤  m N k ∧ m N k  ≤  A k*h-C k*h^2+Q k*h^3 := by
  dsimp only
  have hp := rate_pos (show 0 < N by omega)
  induction k, hk using Nat.le_induction with
  | base => simp [m,E_one,d,A,C,Q]
  | succ k hk ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
    have h₀ : 0 ≤ m N k := by
      rw [← constE N k 0]
      exact monoE N hk (by omega) (fun i _ hi => by dsimp [d]; exact sub_nonneg.mpr (by exact_mod_cast hi))
    rw [m_step,Nat.cast_succ,Astep,Cstep,Qstep]
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_nonneg hp.le h₀]
    · nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le]
    · nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le]

private lemma b_bounds (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ N) :
    let h := rate N
    b N k  ≤  B k*h^2 ∧ B k*h^2 - 4*(k:ℝ)^5*h^3  ≤  b N k := by
  dsimp only
  have hp := rate_pos (show 0 < N by omega)
  induction k, hk using Nat.le_induction with
  | base => simp [b,E_one,d₂,d,B,C,Q]; positivity
  | succ k hk ih =>
    have kn : k ≤ N := by omega
    obtain ⟨hu,hl⟩ := ih kn
    obtain ⟨mu,ml,-⟩ := m_bounds N hk kn
    have bp := b_pos N hk kn
    have nr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have W : 0 ≤ 2*rate N*((k:ℝ)-1) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left mu W
    have h₂ := mul_le_mul_of_nonneg_left ml W
    have h₃ := mul_le_mul_of_nonneg_left hu hp.le
    rw [b_step,Nat.cast_succ,Bstep]
    constructor
    · nlinarith [mul_nonneg hp.le bp]
    · have err : (2*((k:ℝ)-1)*C k+2*B k)*(rate N)^3  ≤  4*((k+1:ℝ)^5-k^5)*(rate N)^3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold C B Q C
        nlinarith [sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)^3 by positivity,show 0 ≤ (k:ℝ)^4 by positivity]
      nlinarith only [hl,h₂,h₃,err]

private lemma weight_step (N k : ℕ) (hk : 1 ≤ k) (hn : k ≤ N) (f g : ℕ → ℕ → ℝ) (c : ℝ)
    (hf : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ f k i)
    (hrep : ∀ i, f (k+1) i = f k i+c*g k i) (hnew : ∀ i, f (k+1) (i+1)=f k i) :
    weight f N (k+1) ≤ weight f N k + c*rate N*E N k (g k) := by
  change E N k (fun i => (i:ℝ)/N*(f (k+1) i/(i:ℝ))+
    (1-(i:ℝ)/N)*(f (k+1) (i+1)/(i+1:ℕ))) ≤ _
  calc _ ≤ E N k (fun i => 1*(f k i/(i:ℝ))+(c*rate N)*g k i+0) := by
             apply monoE N hk hn
             intro i hi hj
             have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
             have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
             have prob : (i:ℝ)/N ≤ 1 := (div_le_one np).mpr (by exact_mod_cast hj.trans hn)
             rw [hrep,hnew,Nat.cast_succ]
             calc _ ≤ (i:ℝ)/N*((f k i+c*g k i)/i)+(1-(i:ℝ)/N)*(f k i/i) := by
                        apply add_le_add le_rfl
                        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr prob)
                        exact div_le_div_of_nonneg_left (hf i hi hj) ip (by linarith)
                  _ = _ := by unfold rate; field_simp; ring
       _ = _ := by rw [combine]; simp [weight]

private lemma A_le (k : ℕ) : A k ≤ (k:ℝ)^2 := by unfold A; nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k]
private lemma B_le {k : ℕ} (hk : 1 ≤ k) : B k ≤ (k:ℝ)^4 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold B Q C
  push_cast
  nlinarith [show 0 ≤ (t:ℝ)^3 by positivity,show 0 ≤ (t:ℝ)^4 by positivity,sq_nonneg (t:ℝ)]

private lemma weight_bounds (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ N) :
    weight d N k ≤ k*rate N ∧ weight d₂ N k ≤ 2*(k:ℝ)^3*rate N^2 ∧
    weight d₃ N k ≤ 3*(k:ℝ)^5*rate N^3 := by
  have hp := rate_pos (show 0 < N by omega)
  induction k, hk using Nat.le_induction with
  | base => simp [weight,E_one,d₃,d₂,d]; exact ⟨hp.le,by positivity,by positivity⟩
  | succ k hk ih =>
    have kn : k ≤ N := by omega
    obtain ⟨w₁,w₂,w₃⟩ := ih kn
    have s₁ := weight_step N k hk kn d (fun _ _ => 1) 1
      (fun i _ h => by dsimp [d]; exact sub_nonneg.mpr (by exact_mod_cast h))
      (fun i => by simp [d]; ring) (fun i => by simp [d])
    have s₂ := weight_step N k hk kn d₂ d 2 (fun _ _ h => nonneg₂ h)
      (fun i => by simp [d₂,d]; ring) (fun i => by simp [d₂,d])
    have s₃ := weight_step N k hk kn d₃ d₂ 3 (fun _ _ h => nonneg₃ h)
      (fun i => by simp [d₃,d₂,d]; ring) (fun i => by simp [d₃,d₂,d])
    rw [constE] at s₁
    change _ ≤ _+2*rate N*m N k at s₂
    change _ ≤ _+3*rate N*b N k at s₃
    have hM := (m_bounds N hk kn).1.trans (mul_le_mul_of_nonneg_right (A_le k) hp.le)
    have hB := (b_bounds N hk kn).1.trans (mul_le_mul_of_nonneg_right (B_le hk) (sq_nonneg _))
    rw [Nat.cast_succ]
    refine ⟨by linarith,?_,?_⟩
    · have err : (k:ℝ)^3+k^2 ≤ ((k:ℝ)+1)^3 := by nlinarith
      nlinarith only [s₂,w₂,mul_le_mul_of_nonneg_left hM hp.le,
        mul_le_mul_of_nonneg_right err (sq_nonneg (rate N))]
    · have err : (k:ℝ)^5+k^4 ≤ ((k:ℝ)+1)^5 := by
        nlinarith [sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)^3 by positivity,show 0 ≤ (k:ℝ)^4 by positivity]
      nlinarith only [s₃,w₃,mul_le_mul_of_nonneg_left hB hp.le,
        mul_le_mul_of_nonneg_right err (pow_nonneg hp.le 3)]

private noncomputable def recip (N k : ℕ) := E N k (fun i => (i:ℝ)⁻¹-(k:ℝ)⁻¹)
private noncomputable def logs (N k : ℕ) := E N k (fun i => Real.log k-Real.log i)
private noncomputable def t₂ (k : ℝ) := k*(k-1)
private noncomputable def t₃ (k : ℝ) := k*(k-1)*(k-2)

private lemma newton (N k : ℕ) (hk : 3 ≤ k) (hn : k ≤ N) :
    recip N k = m N k/t₂ k + b N k/t₃ k + weight d₃ N k/t₃ k := by
  let a := (t₂ k)⁻¹
  let b' := (t₃ k)⁻¹
  have kr : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  calc _ = E N k ((a • d k+b' • d₂ k) + b' • (fun i => d₃ k i/(i:ℝ))) := by
             apply eqE N (by omega) hn
             intro i hi hj
             have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
             change (i:ℝ)⁻¹-(k:ℝ)⁻¹ = a*d k i+b'*d₂ k i+b'*(d₃ k i/i)
             dsimp [a,b',d,d₂,d₃,t₂,t₃]
             field_simp [show (k:ℝ)≠0 by linarith,show (k:ℝ)-1≠0 by linarith,show (k:ℝ)-2≠0 by linarith]
             ring
       _ = _ := by rw [map_add,map_add,map_smul,map_smul,map_smul]; dsimp [a,b',m,b,weight]; ring

private lemma log_bounds (N k : ℕ) (hk : 1 ≤ k) (hn : k ≤ N) :
    m N k/k ≤ logs N k ∧ logs N k ≤ m N k/k+(weight d₂ N k+weight d N k)/k := by
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h (i : ℕ) (hi : 1 ≤ i) : d k i/k ≤ Real.log k-Real.log i ∧
      Real.log k-Real.log i ≤ d k i/k+(d₂ k i/i+d k i/i)/k := by
    have ir : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    have L := Real.log_le_sub_one_of_pos (div_pos ir kr)
    have U := Real.log_le_sub_one_of_pos (div_pos kr ir)
    rw [Real.log_div ir.ne' kr.ne'] at L
    rw [Real.log_div kr.ne' ir.ne'] at U
    have hL : d k i/k = 1-i/(k:ℝ) := by unfold d; field_simp
    have hU : d k i/k+(d₂ k i/i+d k i/i)/k = k/(i:ℝ)-1 := by dsimp [d,d₂]; field_simp; ring
    rw [hU,hL]; constructor <;> linarith
  have L := monoE N hk hn (f := (k:ℝ)⁻¹ • d k) (g := fun i => Real.log k-Real.log i)
    (fun i hi _ => by change (k:ℝ)⁻¹*d k i ≤ _; simpa [div_eq_mul_inv,mul_comm] using (h i hi).1)
  have U := monoE N hk hn (f := fun i => Real.log k-Real.log i)
    (g := (k:ℝ)⁻¹ • (d k + ((fun i => d₂ k i/(i:ℝ))+(fun i => d k i/(i:ℝ)))))
    (fun i hi _ => by change _ ≤ (k:ℝ)⁻¹*(d k i+(_+_)); simpa only [div_eq_mul_inv,mul_add,add_mul,mul_comm (k:ℝ)⁻¹] using (h i hi).2)
  rw [map_smul] at L U
  rw [map_add,map_add] at U
  change (k:ℝ)⁻¹*m N k ≤ logs N k at L
  change logs N k ≤ (k:ℝ)⁻¹*(m N k+(weight d₂ N k+weight d N k)) at U
  simp only [div_eq_mul_inv]
  constructor <;> linarith only [L,U]

private lemma collisions (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) :
    t₂ k*rate N/4 ≤ m N k := by
  have h := rate_pos (show 0 < N by omega)
  have kr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have kn : (k:ℝ)*rate N ≤ 1 := by
    rw [rate,← div_eq_mul_inv]; exact (div_le_one (by exact_mod_cast (show 0 < N by omega))).mpr (by exact_mod_cast hn)
  have hl := (m_bounds N (by omega) hn).2.1
  unfold t₂ A C at *
  have hkk : 0 ≤ (k:ℝ)*((k:ℝ)-1)*rate N := mul_nonneg (mul_nonneg (by positivity) (by linarith)) h.le
  nlinarith only [hl,mul_le_mul_of_nonneg_right kn hkk,hkk,
    mul_nonneg hkk h.le]

private lemma recip_low (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) :
    rate N/4 ≤ recip N k := by
  have kr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have kt : 0 < t₂ k := by unfold t₂; exact mul_pos (by linarith) (by linarith)
  have H := monoE N (by omega : 1 ≤ k) hn (f := (t₂ k)⁻¹ • d k)
    (g := fun i => (i:ℝ)⁻¹-(k:ℝ)⁻¹) (fun i hi hj => by
      change (t₂ k)⁻¹*d k i ≤ _
      by_cases he : i=k
      · simp [he,d]
      · have ir : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
        have ik : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
        have Z : d k i/((k:ℝ)*i) = (i:ℝ)⁻¹-(k:ℝ)⁻¹ := by unfold d; field_simp
        rw [← Z,mul_comm,← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left (by dsimp [d]; linarith) (by positivity)
        unfold t₂
        nlinarith [mul_le_mul_of_nonneg_left ik (show 0 ≤ (k:ℝ) by positivity)])
  rw [map_smul] at H
  change (t₂ k)⁻¹*m N k ≤ recip N k at H
  apply le_trans _ H
  rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ kt]
  linarith only [collisions N k hk hn]

private lemma recip_approx (N k : ℕ) (hk : 3 ≤ k) (hn : k ≤ N) :
    let h := rate N
    |recip N k - (h/2+((k:ℝ)-1)*h^2/12)| ≤ 64*(k:ℝ)^2*h^3 := by
  dsimp only
  have hp := rate_pos (show 0 < N by omega)
  have kr : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have e₂ : 0 < t₂ k := by unfold t₂; exact mul_pos (by linarith) (by linarith)
  have e₃ : 0 < t₃ k := by unfold t₃; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hQ : Q k ≤ (k:ℝ)^2*t₂ k := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold Q t₂; push_cast
    nlinarith [sq_nonneg (t:ℝ),show 0 ≤ (t:ℝ)^3 by positivity,show 0 ≤ (t:ℝ)^4 by positivity]
  have h₅ : (k:ℝ)^5 ≤ 9*(k:ℝ)^2*t₃ k := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold t₃; push_cast
    nlinarith [sq_nonneg (t:ℝ),show 0 ≤ (t:ℝ)^3 by positivity,show 0 ≤ (t:ℝ)^4 by positivity,show 0 ≤ (t:ℝ)^5 by positivity]
  have m₀ := (m_bounds N (by omega) hn).2
  have b₀ := b_bounds N (by omega) hn
  have wlo : 0 ≤ weight d₃ N k := by
    rw [← constE N k 0]
    exact monoE N (by omega) hn (fun i _ hi => div_nonneg (nonneg₃ hi) (by positivity))
  have whi := (weight_bounds N (by omega) hn).2.2
  let Y := (k:ℝ)^2*(rate N)^3
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have mhi : m N k/t₂ k ≤ (A k*rate N-C k*(rate N)^2)/t₂ k + Y := by
    rw [div_add',div_le_div_iff_of_pos_right e₂]
    · dsimp [Y]
      nlinarith only [m₀.2,mul_le_mul_of_nonneg_right hQ (pow_nonneg hp.le 3)]
    · exact e₂.ne'
  have mlo := div_le_div_of_nonneg_right m₀.1 e₂.le
  have bhi := div_le_div_of_nonneg_right b₀.1 e₃.le
  have blo : B k*rate N^2/t₃ k-36*Y ≤ b N k/t₃ k := by
    rw [div_sub',div_le_div_iff_of_pos_right e₃]
    · dsimp [Y]
      nlinarith only [b₀.2,mul_le_mul_of_nonneg_right h₅ (pow_nonneg hp.le 3)]
    · exact e₃.ne'
  have whi' : weight d₃ N k/t₃ k ≤ 27*Y := by
    rw [div_le_iff₀ e₃]
    dsimp [Y]
    nlinarith only [whi,mul_le_mul_of_nonneg_right h₅ (pow_nonneg hp.le 3)]
  have c : (A k*rate N-C k*rate N^2)/t₂ k + B k*rate N^2/t₃ k =
      rate N/2+((k:ℝ)-1)*rate N^2/12 := by
    dsimp [A,B,Q,C,t₂,t₃]
    field_simp [show (k:ℝ)≠0 by linarith,show (k:ℝ)-1≠0 by linarith,show (k:ℝ)-2≠0 by linarith]
    ring
  rw [newton N k hk hn,← c,abs_le]
  dsimp [Y] at *
  constructor <;> linarith only [mhi,mlo,bhi,blo,whi',div_nonneg wlo e₃.le,hY]

private lemma log_approx (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) :
    let h := rate N
    |logs N k-((k:ℝ)-1)*h/2| ≤ h+3*(k:ℝ)^2*h^2 := by
  dsimp only
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp := rate_pos (show 0 < N by omega)
  have L := log_bounds N k (by omega) hn
  have M := m_bounds N (by omega) hn
  obtain ⟨W,V,-⟩ := weight_bounds N (by omega) hn
  have H : C k ≤ (k:ℝ)^3 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold C; push_cast
    nlinarith [sq_nonneg (t:ℝ),show 0 ≤ (t:ℝ)^3 by positivity]
  rw [div_le_iff₀ kr] at L
  have hi : logs N k*(k:ℝ) ≤ m N k+(weight d₂ N k+weight d N k) := by
    apply (le_div_iff₀ kr).mp
    rw [add_div]; exact L.2
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ kr).mp
    have h₁ := M.2.1
    unfold A at h₁
    nlinarith only [h₁,L.1,mul_le_mul_of_nonneg_right H (sq_nonneg (rate N)),
      mul_nonneg kr.le hp.le,mul_nonneg (pow_nonneg kr.le 3) (sq_nonneg (rate N))]
  · apply (mul_le_mul_iff_left₀ kr).mp
    have h₁ := M.1
    unfold A at h₁
    nlinarith only [h₁,hi,W,V,mul_nonneg (pow_nonneg kr.le 3) (sq_nonneg (rate N))]

private lemma rate_cancel {N : ℕ} (h : 0 < N) : (N:ℝ)*rate N=1 := mul_inv_cancel₀ (by exact_mod_cast h.ne')

private lemma drift (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) :
    |2*(N:ℝ)*recip N k-logs N k/3-1| ≤ 130*(rate N+(k:ℝ)^2*rate N^2) := by
  have hp := rate_pos (show 0 < N by omega)
  have can := rate_cancel (show 0 < N by omega)
  by_cases he : k=2
  · subst k
    have H (f : ℕ → ℝ) : E N 2 f = rate N*f 1+(1-rate N)*f 2 := by simp [E,occupied,rate]
    have rr : recip N 2 = rate N/2 := by unfold recip; rw [H]; norm_num; ring
    have ll : logs N 2 = rate N*Real.log 2 := by unfold logs; rw [H]; simp
    rw [rr,ll,abs_le]
    have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    have hl' := Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ))
    norm_num at *
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hp.le,mul_nonneg hp.le hl',sq_nonneg (rate N)]
  · have hr := abs_le.mp (recip_approx N k (by omega) hn)
    have hl := abs_le.mp (log_approx N k hk hn)
    have hsc : rate N*(2*(N:ℝ)*recip N k-logs N k/3-1) =
        2*recip N k-rate N*logs N k/3-rate N := by linear_combination 2*recip N k*can
    have dh : 0 ≤ (k:ℝ)^2*rate N^3 := by positivity
    rw [abs_le]
    constructor
    · apply (mul_le_mul_iff_right₀ hp).mp
      rw [hsc]
      nlinarith only [hr.1,mul_le_mul_of_nonneg_left hl.2 hp.le,dh,sq_nonneg (rate N)]
    · apply (mul_le_mul_iff_right₀ hp).mp
      rw [hsc]
      nlinarith only [hr.2,mul_le_mul_of_nonneg_left hl.1 hp.le,dh,sq_nonneg (rate N)]

private noncomputable def diag (N k : ℕ) := E N k (fun i => if i=k then 1 else 0)
private noncomputable def below (k : ℕ) (f : ℕ → ℝ) (i : ℕ) := if i < k then f i else 0
private noncomputable def drop (N k : ℕ) (f : ℕ → ℝ) := f k-E N k f

private lemma diag_lt (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) : diag N k < 1 := by
  have h := collisions N k hk hn
  have nr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp := rate_pos (show 0 < N by omega)
  have hm : 0 < m N k := lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos (by linarith : 0 < (k:ℝ)) (by linarith : 0 < (k:ℝ)-1)) hp) (by norm_num)) h
  let J := fun i : ℕ => if i=k then (1:ℝ) else 0
  have u := monoE N (by omega : 1 ≤ k) hn (f := d k) (g := fun i => (-(k:ℝ))*J i+0*J i+k)
    (fun i _ hi => by by_cases he : i=k <;> simp [d,J,he])
  rw [combine] at u
  change m N k ≤ -(k:ℝ)*diag N k+0*diag N k+k at u
  by_contra! hh
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]

private lemma splitE (N k : ℕ) (hk : 1 ≤ k) (hn : k ≤ N) (f : ℕ → ℝ) :
    E N k f = E N k (below k f)+f k*diag N k := by
  let J := fun i : ℕ => if i=k then (1:ℝ) else 0
  calc _ = E N k (fun i => 1*below k f i+f k*J i+0) := by
             apply eqE N hk hn
             intro i _ hi
             rcases hi.lt_or_eq with h | rfl
             · simp [below,J,h,h.ne]
             · simp [below,J]
       _ = _ := by rw [combine]; simp [diag,J]

private lemma mean_drop (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) : drop N k (meanTime N) = 1 := by
  have hd := diag_lt N k hk hn
  have eq : meanTime N k = (1+E N k (below k (meanTime N)))/(1-diag N k) := by
    rw [meanTime,if_neg (by omega : ¬ k ≤ 1)]
    rfl
  have H := (eq_div_iff (sub_ne_zero.mpr hd.ne')).mp eq
  rw [drop,splitE N k (by omega) hn]
  linarith only [H]

private lemma comparison (N : ℕ) (f g : ℕ → ℝ) (h₁ : f 1 ≤ g 1)
    (hd : ∀ k, 2 ≤ k → k ≤ N → drop N k f ≤ drop N k g) :
    ∀ k, 1 ≤ k → k ≤ N → f k ≤ g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hn
    by_cases he : k=1
    · simpa [he] using h₁
    have hk' : 2 ≤ k := by omega
    have hs := monoE N hk hn (f := below k f) (g := below k g)
      (fun i hi hj => by by_cases h : i < k
                         · simpa [below,h] using ih i h hi (hj.trans hn)
                         · simp [below,h])
    have h := hd k hk' hn
    rw [drop,drop,splitE N k hk hn f,splitE N k hk hn g] at h
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr (diag_lt N k hk' hn))).mp
    linarith only [hs,h]

private lemma drop_eval (N k : ℕ) (f : ℕ → ℝ) : drop N k f = E N k (fun i => f k-f i) := by
  have H := combine N k (-1) 0 (f k) f f
  convert H.symm using 1
  · unfold drop; ring
  · congr 1; funext i; ring

private noncomputable def pot (N k : ℕ) := 2*(N:ℝ)*(1-(k:ℝ)⁻¹)-Real.log k/3
private noncomputable def guard (N k : ℕ) := 8*(1-(k:ℝ)⁻¹)+8*((k:ℝ)-1)*rate N

private lemma dpot (N k : ℕ) : drop N k (pot N) = 2*(N:ℝ)*recip N k-logs N k/3 := by
  rw [drop_eval]
  calc _ = E N k (fun i => (2*(N:ℝ))*((i:ℝ)⁻¹-(k:ℝ)⁻¹)+(-1/3)*(Real.log k-Real.log i)+0) := by
             congr 1; funext i; unfold pot; ring
       _ = _ := by rw [combine]; dsimp [recip,logs]; ring

private lemma dguard (N k : ℕ) : drop N k (guard N) = 8*recip N k+8*rate N*m N k := by
  rw [drop_eval]
  calc _ = E N k (fun i => 8*((i:ℝ)⁻¹-(k:ℝ)⁻¹)+(8*rate N)*d k i+0) := by
             congr 1; funext i; dsimp [guard,d]; ring
       _ = _ := by rw [combine]; dsimp [recip,m]; ring

private lemma guard_bound (N k : ℕ) (hk : 2 ≤ k) (hn : k ≤ N) :
    rate N+(k:ℝ)^2*rate N^2 ≤ drop N k (guard N) := by
  rw [dguard]
  have c := collisions N k hk hn
  have rr := recip_low N k hk hn
  have hp := rate_pos (show 0 < N by omega)
  have kr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have q : (k:ℝ)^2 ≤ 2*t₂ k := by unfold t₂; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr kr)]
  nlinarith only [mul_le_mul_of_nonneg_left c hp.le,rr,hp,mul_le_mul_of_nonneg_right q (sq_nonneg (rate N))]

private lemma drop_linear (N k : ℕ) (a : ℝ) :
    drop N k (fun i => pot N i+a*guard N i) = drop N k (pot N)+a*drop N k (guard N) := by
  unfold drop
  have H := combine N k 1 a 0 (pot N) (guard N)
  simp only [one_mul,add_zero] at H
  rw [H]; ring

private lemma band (N : ℕ) (hn : 2 ≤ N) :
    pot N N-130*guard N N ≤ meanTime N N ∧ meanTime N N ≤ pot N N+130*guard N N := by
  let lo := fun k => pot N k+(-130)*guard N k
  let hi := fun k => pot N k+130*guard N k
  have bb (k : ℕ) (hk : 2 ≤ k) (hj : k ≤ N) :
      drop N k lo ≤ drop N k (meanTime N) ∧ drop N k (meanTime N) ≤ drop N k hi := by
    dsimp only [lo,hi]
    rw [drop_linear,drop_linear,mean_drop N k hk hj]
    have H := abs_le.mp (drift N k hk hj)
    rw [← dpot] at H
    have G := guard_bound N k hk hj
    constructor <;> linarith
  have h₁ : lo 1 ≤ meanTime N 1 := by simp [lo,pot,guard,meanTime]
  have h₂ : meanTime N 1 ≤ hi 1 := by simp [hi,pot,guard,meanTime]
  have LL := comparison N lo (meanTime N) h₁ (fun k hk hj => (bb k hk hj).1) N (by omega) le_rfl
  have UU := comparison N (meanTime N) hi h₂ (fun k hk hj => (bb k hk hj).2) N (by omega) le_rfl
  dsimp [lo,hi] at LL UU
  constructor <;> linarith

private lemma result : type_of% @OMA.S_mo_356587.main := by
  refine ⟨2082,?_⟩
  intro N hn
  have hp := rate_pos (show 0 < N by omega)
  have hc := rate_cancel (show 0 < N by omega)
  have pn : pot N N = 2*(N:ℝ)-Real.log N/3-2 := by
    unfold pot
    change 2*(N:ℝ)*(1-rate N)-_ = _
    linear_combination -2*hc
  have gn : guard N N ≤ 16 := by
    unfold guard
    change 8*(1-rate N)+8*((N:ℝ)-1)*rate N ≤ 16
    nlinarith only [hp,hc]
  obtain ⟨L,U⟩ := band N hn
  rw [pn] at L U
  rw [abs_le]
  constructor <;> linarith

end Ancestry356587

theorem OMA.solution : type_of% @OMA.S_mo_356587.main := by
  exact Ancestry356587.result

