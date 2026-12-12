import OMAReductions.R_OeisA110835_conjecture_R2

-- Reduction OeisA110835.conjecture.R2.H2.R2 of step OeisA110835.conjecture.R2.H2
-- Credit: @bravehon8690

namespace OMA.R_OeisA110835_conjecture_R2_H2_R2

/- The adjacent R1 uses near-balanced products to derive a uniform prime
window. Here only grid intervals minimal under inclusion are retained.
Use the least possible factor sum and then the least possible smaller
factor. A change of one in that factor controls the overshoot, so the
central cells alone handle the whole far range. No statement about
primes in arbitrary short intervals is needed as a separate input. -/

/-- With the least possible sum above 2√x, move as far from the
diagonal as the product constraint allows. -/
lemma balanced (x : ℕ) (hx : 0 < x) :
    ∃ a b : ℕ, b < a ∧ a+b = (4*x).sqrt+1 ∧
      x ≤ a*b ∧ a*b+b ≤ x+a ∧ (a-b)^2 < 2*(a+b) := by
  let u := (4*x).sqrt + 1
  have hi : 4*x < u^2 := Nat.lt_succ_sqrt' _
  have lo : u^2+1 ≤ 4*x+2*u := by
    dsimp [u]
    nlinarith [Nat.sqrt_le' (4*x)]
  let P := fun b : ℕ => b < u-b ∧ x ≤ (u-b)*b
  have hex : ∃ b, P b := by
    let c := (u-1)/2
    have hc : c < u-c := by dsimp [c]; omega
    refine ⟨c,hc,?_⟩
    have h : u = 2*c+1 ∨ u = 2*c+2 := by dsimp [c]; omega
    rcases h with he | he
    · rw [show u-c = c+1 by omega]
      rw [he] at hi
      nlinarith
    · rw [show u-c = c+2 by omega]
      rw [he] at hi
      nlinarith
  let b := Nat.find hex
  let a := u-b
  have h : b < a ∧ x ≤ a*b := Nat.find_spec hex
  obtain ⟨hab,hx'⟩ := h
  have hsum : a+b = u := by dsimp [a] at *; omega
  refine ⟨a,b,hab,hsum,hx',?_,?_⟩
  · have hb : 0 < b := Nat.pos_of_ne_zero fun he => by simp [he] at hx'; omega
    have hp : ¬P (b-1) := Nat.find_min hex (show b-1 < b by omega)
    have he : u-(b-1) = a+1 := by omega
    have hlt : (a+1)*(b-1) < x :=
      lt_of_not_ge fun he' => hp ⟨by omega, by rw [he]; exact he'⟩
    have hb' : b-1+1 = b := by omega
    nlinarith [congrArg (fun z : ℕ => (a+1)*z) hb']
  · have ha : a-b+b = a := by omega
    have hsq : (a-b)^2 + 4*(a*b) = u^2 := by
      rw [← hsum]
      have ht (t y : ℕ) : t^2+4*((t+y)*y) = (t+y+y)^2 := by ring
      simpa only [ha] using ht (a-b) b
    omega

/-- A wide cell contains a cell touching the central strip. -/
lemma descend {n m : ℕ} (hm : 8 ≤ m) (hmn : m < n)
    (hfar : 18*(n+m) ≤ (n-m)^2) :
    ∃ a b : ℕ, 8 ≤ b ∧ b < a ∧ (a-b)^2 < 2*(a+b) ∧
      n*m ≤ a*b ∧ a*(b+1) ≤ n*(m+1) := by
  have hx : 0 < n*m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a,b,hba,hs,hlo,hover,hd⟩ := balanced (n*m) hx
  have hu : a+b ≤ n+m := by
    have h : 4*(n*m) < (n+m)^2 := by
      have he := Nat.pow_lt_pow_left (show 0 < n-m by omega) (by decide : 2 ≠ 0)
      have ht : n-m+m = n := by omega
      have hi (t y : ℕ) : 4*((t+y)*y)+t^2 = (t+y+y)^2 := by ring
      have hj := hi (n-m) m
      rw [ht] at hj
      omega
    have hs' := Nat.sqrt_le' (4*(n*m))
    by_contra! hbad
    have hsq := Nat.pow_le_pow_left (show n+m ≤ (4*(n*m)).sqrt by omega) 2
    omega
  have hg : 3*(a-b) < n-m := by
    have hsq : (3*(a-b))^2 < (n-m)^2 := by
      rw [mul_pow]
      norm_num
      omega
    exact lt_of_not_ge fun h => hsq.not_ge (Nat.pow_le_pow_left h 2)
  have ha : a + (a-b) ≤ n := by omega
  have hb : m ≤ b := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left h (by omega : 0 < n)).not_ge
      (hlo.trans (Nat.mul_le_mul_right _ (show a ≤ n by omega)))
  refine ⟨a,b,by omega,hba,hd,hlo,?_⟩
  simp only [mul_add,mul_one]
  omega

/-- Inside the central strip no strictly shorter admissible cell fits. -/
lemma central_minimal {n m a b : ℕ} (hmn : m < n)
    (hc : (n-m)^2 < 2*(n+m)) (hba : b < a) (han : a < n)
    (hlo : n*m ≤ a*b) : n*(m+1) < a*(b+1) := by
  have ident (v w : ℕ) (hw : w < v) : 4*(v*w)+(v-w)^2 = (v+w)^2 := by
    have ht : v-w+w = v := by omega
    have hi (t y : ℕ) : 4*((t+y)*y)+t^2 = (t+y+y)^2 := by ring
    simpa only [ht] using hi (v-w) w
  have hsum : n+m ≤ a+b := by
    by_contra! h
    have hstep := Nat.pow_le_pow_left (show 1 ≤ a-b by omega) 2
    have hlt : 4*(a*b) < (a+b)^2 := by
      have := ident a b hba
      norm_num at hstep
      omega
    have hsq : (a+b)^2+2*(n+m) ≤ (n+m)^2+1 := by
      have hn : (n+m)^2+1 = (n+m-1)^2+2*(n+m) := by
        have ht : n+m-1+1 = n+m := by omega
        have hi (t : ℕ) : (t+1)^2+1 = t^2+2*(t+1) := by ring
        simpa only [ht] using hi (n+m-1)
      have hh := Nat.pow_le_pow_left (show a+b ≤ n+m-1 by omega) 2
      omega
    have := ident n m hmn
    omega
  have hprod := Nat.mul_lt_mul_of_pos_right (show m+1 < a by omega)
    (show 0 < n-a by omega)
  have hsub : n-a+a = n := by omega
  have ht : (n-a+a)*(m+1) < a*(m+1+(n-a)) := by nlinarith
  rw [hsub] at ht
  exact ht.trans_le (Nat.mul_le_mul_left a (by omega))

/-- The residue test recognizes exactly the cells with no smaller cell inside. -/
lemma residue_test {n m : ℕ} (hm : 8 ≤ m) (_hmn : m < n) :
    (∀ w : ℕ, w < n → n*m ≤ w*(w-1) →
        0 < n*m % w ∧ n + n*m % w < 2*w) ↔
    (∀ w b : ℕ, w < n → 8 ≤ b → b < w → n*m ≤ w*b →
        n*(m+1) < w*(b+1)) := by
  constructor
  · intro h w b hw _ hb hlo
    have ht := h w hw (hlo.trans (Nat.mul_le_mul_left w (by omega)))
    have he := Nat.div_add_mod (n*m) w
    have hlt : n*m / w < b := by
      by_contra! hh
      have := Nat.mul_le_mul_left w hh
      omega
    have hh := Nat.mul_le_mul_left w (show n*m / w + 1 ≤ b by omega)
    simp only [mul_add,mul_one] at hh ⊢
    omega
  · intro h w hw hcap
    have he := Nat.div_add_mod (n*m) w
    have hx : 0 < n*m := Nat.mul_pos (by omega) (by omega)
    have hw0 : 0 < w := Nat.pos_of_ne_zero fun hz => by simp [hz] at hcap; omega
    have lower (b : ℕ) (hlo : n*m ≤ w*b) : 8 ≤ b := by
      by_contra! hsmall
      have := Nat.mul_lt_mul_of_pos_left (show b < m by omega) (by omega : 0 < n)
      have := Nat.mul_le_mul_right b hw.le
      omega
    have hr : 0 < n*m % w := by
      by_contra! hz
      have hq : n*m / w < w := by
        by_contra! hge
        have := Nat.mul_le_mul_left w hge
        have := Nat.mul_lt_mul_of_pos_left (show w-1 < w by omega) hw0
        omega
      have hlo : n*m ≤ w*(n*m / w) := by omega
      have hv := h w _ hw (lower _ hlo) hq hlo
      simp only [mul_add,mul_one] at hv
      omega
    have hq : n*m / w + 1 < w := by
      by_contra! hge
      have := Nat.mul_le_mul_left w (show w-1 ≤ n*m / w by omega)
      omega
    have hlo : n*m ≤ w*(n*m / w+1) := by
      have := Nat.mod_lt (n*m) hw0
      rw [mul_add,mul_one]
      omega
    have hv := h w _ hw (lower _ hlo) hq hlo
    simp only [mul_add,mul_one] at hv
    omega

/-- The innermost, automatically minimal cells. -/
def H1 : Prop := ∀ n m : ℕ, 8 ≤ m → m < n → (n-m)^2 < 2*(n+m) →
  ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1)

/-- Only the outer cells passing a finite remainder test. -/
def H2 : Prop := ∀ n m : ℕ, 8 ≤ m → m < n →
  2*(n+m) ≤ (n-m)^2 → (n-m)^2 < 18*(n+m) →
  (∀ w : ℕ, w < n → n*m ≤ w*(w-1) →
    0 < n*m % w ∧ n + n*m % w < 2*w) →
  ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1)

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2.H2 := by
  intro inner outer n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm hmn
    by_cases hc : (n-m)^2 < 2*(n+m)
    · exact inner n m hm hmn hc
    by_cases hf : 18*(n+m) ≤ (n-m)^2
    · obtain ⟨a,b,hb,hba,hd,hlo,hhi⟩ := descend hm hmn hf
      obtain ⟨p,hp,hpl,hpu⟩ := inner a b hb hba hd
      exact ⟨p,hp,hlo.trans hpl,hpu.trans hhi⟩
    by_cases hmin : ∀ w b : ℕ, w < n → 8 ≤ b → b < w → n*m ≤ w*b →
        n*(m+1) < w*(b+1)
    · exact outer n m hm hmn (le_of_not_gt hc) (lt_of_not_ge hf)
        ((residue_test hm hmn).mpr hmin)
    push Not at hmin
    obtain ⟨w,b,hw,hb,hbw,hlo,hhi⟩ := hmin
    obtain ⟨p,hp,hpl,hpu⟩ := ih w hw b hb hbw
    exact ⟨p,hp,hlo.trans hpl,hpu.trans hhi⟩

theorem necessary (h : OMA.R_OeisA110835_conjecture_R2.H2) : H1 ∧ H2 :=
  ⟨fun n m hm hmn _ => h n m hm hmn, fun n m hm hmn _ _ _ => h n m hm hmn⟩

end OMA.R_OeisA110835_conjecture_R2_H2_R2
