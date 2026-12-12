import OMAReductions.R_oeis_a351871_R1_H2_R1

-- Reduction oeis-a351871.R1.H2.R1.H2.R1
-- Credit: @Aranduil

/-!
A necessary obstruction for a drifting affine tail of A351871.
The gcd of consecutive slopes is constant. Removing it gives a cyclic
word of primitive adjacent pairs. The determinant with the original
entries, after this division, must be integral, periodic and everywhere
nonzero. It therefore supplies a test which only uses one period of the
primitive slopes and the divisor word. Both a unit letter and a letter
of size at least three are compulsory.

For a proposed word u, g is determined by the integer quotients. The
recursion for z has a unique rational periodic solution: if G is the
product of the letters then (G - (-1)^P)*z(0) is determined by forward
substitution. Thus the hypotheses are tests on a single word of positive
integers with no reference to the original sequence or affine base.

H1 concerns ordinary addition at every mixed parity pair. In H2
at least one such pair is divided by a nontrivial odd divisor.
-/
namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R1

lemma on_loop (P : ℕ) (f : ℕ → ℤ) (wrap : f P = f 0)
    (step : ∀ i < P, f (i+1) ≤ f i) (i : ℕ) (hi : i ≤ P) : f i = f 0 := by
  have aux (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P) : f b ≤ f a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih => exact le_trans (step _ (by omega)) (ih (by omega))
  exact le_antisymm (aux 0 i (by omega) hi) (wrap ▸ aux i P hi le_rfl)

lemma contract (P : ℕ) (hp : 0 < P) (f : ℕ → ℤ) (wrap : f P = f 0)
    (step : ∀ i < P, f i = -2 * f (i+1)) : f 0 = 0 := by
  have h := on_loop P (fun i => |f i|) (congrArg (fun x : ℤ => |x|) wrap)
    (by
      intro i hi
      rw [step i hi, abs_mul, show |(-2:ℤ)| = 2 by decide]
      linarith [abs_nonneg (f (i+1))]) 1 hp
  have hh : f 0 = -2 * f 1 := step 0 hp
  rw [hh,abs_mul,show |(-2:ℤ)| = 2 by decide] at h
  have h1 : |f 1| = 0 := by linarith
  rw [hh, abs_eq_zero.mp h1,mul_zero]

lemma spread (P : ℕ) (hp : 0 < P) (v b g : ℕ → ℕ)
    (v0 : v P = v 0) (v1 : v (P+1) = v 1)
    (b0 : b P = b 0 + v 0) (b1 : b (P+1) = b 1 + v 1)
    (pos : ∀ i ≤ P+1, 0 < v i)
    (recb : ∀ i < P, g i*b (i+2) = g i^2 + b i + b (i+1))
    (recv : ∀ i < P, g i*v (i+2) = v i + v (i+1))
    (pg : ∀ i < P, 0 < g i) :
    (∃ i < P, g i = 1) ∧ (∃ i < P, 3 ≤ g i) := by
  have idx (i : ℕ) : i + 1 + 1 = i + 2 := rfl
  let f : ℕ → ℤ := fun i => v i + 2*(v (i+1) : ℤ)
  have wf : f P = f 0 := by simp [f,v0,v1]
  have no : ¬ (∀ i < P, f (i+1) = f i) := by
    intro he
    have hg (i : ℕ) (hi : i < P) : g i = 2 := by
      have hh := he i hi
      simp only [f, idx] at hh
      have hv := recv i hi
      exact Nat.eq_of_mul_eq_mul_right (pos (i+2) (by omega)) (by omega)
    have h01 : v 0 = v 1 := by
      have h := contract P hp (fun i => (v i : ℤ)-v (i+1)) (by simp [v0,v1]) (by
        intro i hi
        have := he i hi
        simp only [f, idx] at this
        rw [idx]
        omega)
      exact_mod_cast sub_eq_zero.mp h
    let d (i : ℕ) : ℤ := 3*((b (i+1) : ℤ)-b i)-4
    have h := contract P hp d (by simp only [d,b0,b1,Nat.zero_add]; omega) (by
      intro i hi
      have := recb i hi
      rw [hg i hi] at this
      simp only [d,idx]
      omega)
    dsimp [d] at h
    omega
  constructor
  · by_contra! h
    have hn (i : ℕ) (hi : i < P) : f (i+1) ≤ f i := by
      have h2 : 2 ≤ g i := by have := pg i hi; have := h i hi; omega
      have := Nat.mul_le_mul_right (v (i+2)) h2
      have := recv i hi
      simp only [f,idx]
      omega
    exact no fun i hi => (on_loop P f wf hn _ hi).trans (on_loop P f wf hn i hi.le).symm
  · by_contra! h
    have hn (i : ℕ) (hi : i < P) : -f (i+1) ≤ -f i := by
      have hh := Nat.mul_le_mul_right (v (i+2)) (show g i ≤ 2 by have := h i hi; omega)
      have := recv i hi
      simp only [f,idx]
      omega
    have he := on_loop P (fun i => -f i) (congrArg Neg.neg wf) hn
    exact no fun i hi => neg_injective ((he _ hi).trans (he i hi.le).symm)

lemma nonzero_det {a b x y : ℕ} (ha : 0 < a) (hx : 0 < x)
    (hg : (a+x).gcd (b+y) = a.gcd b) :
    (b : ℤ)*x - (a : ℤ)*y ≠ 0 := by
  intro h
  have eq : b*x = a*y := by exact_mod_cast sub_eq_zero.mp h
  have h1 : a*(b+y) = (a+x)*b := by nlinarith
  have h2 : a*(a.gcd b) = (a+x)*(a.gcd b) := by
    calc
      _ = (a*(a+x)).gcd (a*(b+y)) := by rw [Nat.gcd_mul_left,hg]
      _ = ((a+x)*a).gcd ((a+x)*b) := by rw [h1,mul_comm a (a+x)]
      _ = _ := Nat.gcd_mul_left _ _ _
  have := Nat.gcd_pos_of_pos_left b ha
  nlinarith

lemma positive_slopes (P : ℕ) (hp : 0 < P) (v g : ℕ → ℕ)
    (h0 : 0 < v 0) (h1 : v (P+1) = v 1)
    (recv : ∀ i < P, g i*v (i+2) = v i + v (i+1)) :
    ∀ i ≤ P+1, 0 < v i := by
  have aux (j : ℕ) (hj : j ≤ P) : 0 < v j + v (j+1) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := recv j (by omega)
      have h' := ih (by omega)
      by_contra! hle
      change v (j+1) + v (j+2) ≤ 0 at hle
      rw [show v (j+2) = 0 by omega,mul_zero] at h
      omega
  have aux' (j : ℕ) (hj : j < P) : 0 < v (j+2) := by
    have h := recv j hj
    have := aux j hj.le
    by_contra! hle
    rw [show v (j+2) = 0 by omega,mul_zero] at h
    omega
  rintro (_|_|j) hj
  · exact h0
  · rw [← h1,show P+1 = P-1+2 by omega]
    exact aux' _ (by omega)
  · exact aux' _ (by omega)


lemma constant_gcd {P : ℕ} (v g : ℕ → ℕ)
    (v0 : v P = v 0) (v1 : v (P+1) = v 1)
    (pos : ∀ i ≤ P+1, 0 < v i)
    (recv : ∀ i < P, g i*v (i+2) = v i + v (i+1)) :
    ∀ i ≤ P, (v i).gcd (v (i+1)) = (v 0).gcd (v 1) := by
  let d (i : ℕ) := (v i).gcd (v (i+1))
  have hd (i : ℕ) (hi : i < P) : d (i+1) ∣ d i := by
    have h : d (i+1) ∣ v (i+1) := Nat.gcd_dvd_left _ _
    have h' : d (i+1) ∣ v (i+2) := Nat.gcd_dvd_right _ _
    have hs := dvd_mul_of_dvd_right h' (g i)
    rw [recv i hi] at hs
    exact Nat.dvd_gcd ((Nat.dvd_add_left h).mp hs) h
  have h := on_loop P (fun i => (d i : ℤ)) (by simp [d,v0,v1]) (by
    intro i hi
    exact_mod_cast Nat.le_of_dvd (show 0 < d i from
      Nat.gcd_pos_of_pos_left _ (pos i (by omega))) (hd i hi))
  intro i hi
  exact_mod_cast h i hi

lemma det_update (b v g : ℕ → ℕ) (i : ℕ)
    (hb : g i*b (i+2) = g i^2 + b i + b (i+1))
    (hv : g i*v (i+2) = v i + v (i+1)) :
    (b (i+1) : ℤ)*v i - (b i : ℤ)*v (i+1) +
      (g i : ℤ)*((b (i+2) : ℤ)*v (i+1) - (b (i+1) : ℤ)*v (i+2)) =
      (g i : ℤ)^2 * v (i+1) := by
  have hb' : (g i : ℤ)*b (i+2) = (g i : ℤ)^2 + b i + b (i+1) := by exact_mod_cast hb
  have hv' : (g i : ℤ)*v (i+2) = (v i : ℤ) + v (i+1) := by exact_mod_cast hv
  linear_combination (v (i+1) : ℤ) * hb' - (b (i+1) : ℤ) * hv'

/-- The obstructions only need the first two gcd samples, k=0 and k=1. -/
theorem primitive_certificate (P : ℕ) (b v : ℕ → ℕ) (hp : 0 < P)
    (pb : ∀ i ≤ P+1, 0 < b i)
    (b0 : b P = b 0 + v 0) (b1 : b (P+1) = b 1 + v 1)
    (v0 : v P = v 0) (v1 : v (P+1) = v 1)
    (h : ∀ i < P, let g := (b i).gcd (b (i+1))
      g * b (i+2) = g^2 + b i + b (i+1) ∧ g * v (i+2) = v i + v (i+1) ∧
        (b i + v i).gcd (b (i+1) + v (i+1)) = g)
    (h0 : 0 < v 0) :
    ∃ (D : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ),
      0 < D ∧ (∀ i ≤ P+1, v i = D*u i) ∧ (∀ i ≤ P+1, 0 < u i) ∧
      (∀ i < P, g i = (b i).gcd (b (i+1)) ∧ g i ∣ D) ∧
      u P = u 0 ∧ u (P+1) = u 1 ∧ z P = z 0 ∧
      (∃ i < P, g i = 1) ∧ (∃ i < P, 3 ≤ g i) ∧
      ∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
        g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
        z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1) := by
  let g (i : ℕ) := (b i).gcd (b (i+1))
  have pg (i : ℕ) (hi : i < P) : 0 < g i := Nat.gcd_pos_of_pos_left _ (pb i (by omega))
  have hv (i : ℕ) (hi : i < P) : g i*v (i+2) = v i + v (i+1) := (h i hi).2.1
  have pos := positive_slopes P hp v g h0 v1 hv
  obtain ⟨hl,hh⟩ := spread P hp v b g v0 v1 b0 b1 pos (fun i hi => (h i hi).1) hv pg
  let D := (v 0).gcd (v 1)
  have pd : 0 < D := Nat.gcd_pos_of_pos_left _ h0
  have eq := constant_gcd v g v0 v1 pos hv
  have dv (i : ℕ) (hi : i ≤ P+1) : D ∣ v i := by
    by_cases hle : i ≤ P
    · change (v 0).gcd (v 1) ∣ v i
      rw [← eq i hle]
      exact Nat.gcd_dvd_left _ _
    · rw [show i = P+1 by omega,v1]
      exact Nat.gcd_dvd_right _ _
  let u (i : ℕ) := v i / D
  have factor (i : ℕ) (hi : i ≤ P+1) : v i = D*u i := (Nat.mul_div_cancel' (dv i hi)).symm
  have pu (i : ℕ) (hi : i ≤ P+1) : 0 < u i := Nat.div_pos (Nat.le_of_dvd (pos i hi) (dv i hi)) pd
  have hg (i : ℕ) (hi : i < P) : g i ∣ D := by
    have hh := (h i hi).2.2
    have ha := Nat.gcd_dvd_left (b i + v i) (b (i+1) + v (i+1))
    have hb := Nat.gcd_dvd_right (b i + v i) (b (i+1) + v (i+1))
    rw [hh] at ha hb
    change g i ∣ (v 0).gcd (v 1)
    rw [← eq i hi.le]
    exact Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp ha)
      ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hb)
  have hu0 : u P = u 0 := by unfold u; rw [v0]
  have hu1 : u (P+1) = u 1 := by unfold u; rw [v1]
  let z (i : ℕ) : ℤ := (b (i+1) : ℤ)*u i - (b i : ℤ)*u (i+1)
  have hz : z P = z 0 := by
    simp only [z,b0,b1,hu0,hu1,Nat.zero_add]
    rw [factor 0 (by omega),factor 1 (by omega)]
    push_cast
    ring
  refine ⟨D,u,g,z,pd,factor,pu,fun i hi => ⟨rfl,hg i hi⟩,hu0,hu1,hz,hl,hh,?_⟩
  intro i hi
  have hu : g i * u (i+2) = u i + u (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left pd
    rw [mul_left_comm D,mul_add D,← factor _ (by omega),← factor _ (by omega),← factor _ (by omega)]
    exact hv i hi
  refine ⟨pg i hi,?_,hu,?_,det_update b u g i (h i hi).1 hu⟩
  · have hh := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left
      (v (i+1)) (pos i (by omega)))
    rw [eq i hi.le] at hh
    exact hh
  · intro hn
    have hz' := nonzero_det (pb i (by omega)) (pos i (by omega)) (h i hi).2.2
    apply hz'
    rw [factor i (by omega),factor (i+1) (by omega)]
    push_cast
    unfold z at hn
    linear_combination (D : ℤ)*hn

lemma par_gcd (a b : ℕ) : 2 ∣ a.gcd b ↔ 2 ∣ a ∧ 2 ∣ b :=
  ⟨fun h => ⟨h.trans (Nat.gcd_dvd_left _ _),h.trans (Nat.gcd_dvd_right _ _)⟩,
    fun h => Nat.dvd_gcd h.1 h.2⟩

lemma even_letters (a b c g : ℕ) (hc : a.Coprime b)
    (hu : g*c = a+b) (he : 2 ∣ g) : a%2 = 1 ∧ b%2 = 1 := by
  have hv : 2 ∣ a+b := hu ▸ dvd_mul_of_dvd_left he c
  have ne : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    intro h
    have := (par_gcd a b).mpr h
    rw [hc.gcd_eq_one] at this
    omega
  omega

/-- Each odd entry of the base forces an even entry of the primitive
slope word at the same place. In particular the parity of every gcd
letter can be read off from the slopes alone. -/
theorem parity (P : ℕ) (u b g : ℕ → ℕ) (D : ℕ)
    (hp : 2 ≤ P)
    (b0 : b P = b 0 + D*u 0)
    (u0 : u P = u 0) (u1 : u (P+1) = u 1)
    (g0 : g P = g 0) (hm : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hg : ∀ i ≤ P, g i = (b i).gcd (b (i+1)))
    (hd : ∀ i < P, g i ∣ D)
    (hb : ∀ i < P, g i*b (i+2) = g i^2 + b i + b (i+1))
    (hu : ∀ i < P, g i*u (i+2) = u i + u (i+1))
    (cop : ∀ i < P, (u i).Coprime (u (i+1))) :
    ∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1) := by
  simp only [Nat.odd_iff] at hm
  have odd_step (i : ℕ) (hi : i < P) (h : b i % 2 ≠ b (i+1) % 2) :
      2 ∣ b (i+2) := by
    have hg' := par_gcd (b i) (b (i+1))
    rw [← hg i hi.le] at hg'
    have h1 : g i % 2 = 1 := by omega
    have he := congrArg (· % 2) (hb i hi)
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod (g i^2), pow_two, Nat.mul_mod (g i) (g i),
      h1] at he
    omega
  have mix (i : ℕ) (hi : i ≤ P) : ¬ (b i % 2 = 1 ∧ b (i+1) % 2 = 1) := by
    induction i with
    | zero => exact hm
    | succ i ih =>
      have h := ih (by omega)
      rintro ⟨h1,h2⟩
      change b (i+2) % 2 = 1 at h2
      have := odd_step i (by omega) (by omega)
      omega
  have hn (i : ℕ) (hi : i < P) (h : b i % 2 = 1) : 2 ∣ g (i+1) := by
    have := mix i hi.le
    rw [hg _ hi,par_gcd]
    exact ⟨by change 2 ∣ b (i+1); omega,odd_step i hi (by omega)⟩
  have gd (j : ℕ) (hj : j ≤ P) : g j ∣ D := by
    by_cases h : j < P
    · exact hd j h
    rw [show j = P by omega,g0]
    exact hd 0 (by omega)
  have he : 2 ∣ D := by
    by_cases h0 : b 0 % 2 = 1
    · exact (hn 0 (by omega) h0).trans (gd 1 (by omega))
    by_cases h1 : b 1 % 2 = 1
    · exact (hn 1 (by omega) h1).trans (gd 2 hp)
    apply dvd_trans _ (gd 0 (by omega))
    rw [hg 0 (by omega),par_gcd]
    exact ⟨by omega,by change 2 ∣ b 1; omega⟩
  have odds (i : ℕ) (hi : i ≤ P) (h : 2 ∣ g i) :
      u i % 2 = 1 ∧ u (i+1) % 2 = 1 := by
    by_cases ht : i < P
    · exact even_letters _ _ _ _ (cop i ht) (hu i ht) h
    obtain rfl : i = P := by omega
    rw [u0,u1]
    rw [g0] at h
    exact even_letters _ _ _ _ (cop 0 (by omega)) (hu 0 (by omega)) h
  have hb_even (i : ℕ) (hi : i < P) (h : b i % 2 = 1) : u i % 2 = 0 := by
    have h' := odds (i+1) hi (hn i hi h)
    change u (i+1)%2 = 1 ∧ u (i+2)%2 = 1 at h'
    have hg' := par_gcd (b i) (b (i+1))
    rw [← hg i hi.le] at hg'
    have h1 : g i % 2 = 1 := by omega
    have hu' := congrArg (· % 2) (hu i hi)
    rw [Nat.mul_mod,Nat.add_mod,h1,h'.2,h'.1] at hu'
    omega
  have allEven (i : ℕ) (hi : i ≤ P) (h : b i%2 = 1) : u i%2 = 0 := by
    by_cases hh : i < P
    · exact hb_even i hh h
    obtain rfl : i = P := by omega
    rw [u0]
    rw [b0] at h
    have := dvd_mul_of_dvd_left he (u 0)
    exact hb_even 0 (by omega) (by omega)
  intro i hi
  refine ⟨odds i hi.le,?_⟩
  intro h
  rw [hg i hi.le,par_gcd]
  constructor
  · by_contra hn
    have := allEven i hi.le (by omega)
    omega
  · by_contra hn
    have := allEven (i+1) hi (by omega)
    omega

def H1 : Prop := ∀ (P : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ),
    2 ≤ P → (∀ i ≤ P+1, 0 < u i) →
    u P = u 0 → u (P+1) = u 1 → z P = z 0 →
    (∃ i < P, g i = 1) → (∃ i < P, 3 ≤ g i) →
    (∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1)) →
    (∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1)) →
    (∀ i < P, 2 ∣ g i ∨ g i = 1) → False

def H2 : Prop := ∀ (P : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ),
    2 ≤ P → (∀ i ≤ P+1, 0 < u i) →
    u P = u 0 → u (P+1) = u 1 → z P = z 0 →
    (∃ i < P, g i = 1) → (∃ i < P, 3 ≤ g i) →
    (∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1)) →
    (∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1)) →
    (∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1) → False

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1.H2 := by
  intro h1 h2 P b v hp pb hm b0 b1 v0 v1 h
  by_contra hv
  have ha (i : ℕ) (hi : i < P) : (b i + v i).gcd (b (i+1) + v (i+1)) =
      (b i).gcd (b (i+1)) := by
    simpa only [one_mul] using (h i hi).2.2 1 (by omega)
  obtain ⟨D,u,g,z,_,fac,pu,gd,hu0,hu1,hz,hl,hh,step⟩ :=
    primitive_certificate P b v hp pb b0 b1 v0 v1
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1,ha i hi⟩) (by omega)
  have hp2 : 2 ≤ P := by
    obtain ⟨i,hi,hu⟩ := hl
    obtain ⟨j,hj,hv⟩ := hh
    by_contra! hlt
    rw [show j = i by omega,hu] at hv
    omega
  let G (i : ℕ) := (b i).gcd (b (i+1))
  have wrap : G P = G 0 := by
    unfold G
    rw [b0,b1]
    exact ha 0 hp
  have pg := parity P u b G D hp2 (by rw [b0,fac 0 (by omega)]) hu0 hu1 wrap hm
    (fun _ _ => rfl) (fun i hi => by
      change (b i).gcd (b (i+1)) ∣ D
      rw [← (gd i hi).1]
      exact (gd i hi).2)
    (fun i hi => (h i hi).1)
    (fun i hi => by
      change (b i).gcd (b (i+1)) * u (i+2) = _
      rw [← (gd i hi).1]
      exact (step i hi).2.2.1)
    (fun i hi => (step i hi).2.1)
  have pe (i : ℕ) (hi : i < P) : 2 ∣ g i ↔ (u i%2 = 1 ∧ u (i+1)%2 = 1) := by
    rw [(gd i hi).1]
    exact pg i hi
  by_cases hodd : ∀ i < P, 2 ∣ g i ∨ g i = 1
  · exact h1 P u g z hp2 pu hu0 hu1 hz hl hh step pe hodd
  · push Not at hodd
    exact h2 P u g z hp2 pu hu0 hu1 hz hl hh step pe hodd

end OMA.R_oeis_a351871_R1_H2_R1_H2_R1
