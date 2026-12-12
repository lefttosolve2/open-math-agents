import OMAReductions.R_oeis_a278937_R3

/-!
The first three occupied positions of a normalized zero-one root are 0, a, b.
For b = 2a the cube has a 6 at position 2a. Otherwise the two distinct
cross terms at a+b give a 6, and a root digit there can only raise it to 9.
The block bounds below certify that lower positions cannot carry into it.
-/

namespace CubeWindow

private theorem digitLimit {n : ℕ} (h : ∀ d ∈ Nat.digits 10 n, d ≤ 3) (e : ℕ) :
    n / 10^e % 10 ≤ 3 := by
  induction e generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    by_cases hn : n = 0
    · simp [hn]
    · exact h _ (by rw [Nat.digits_eq_cons_digits_div (by decide) hn]; simp)
  | succ e ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply ih
    intro d hd
    by_cases hn : n = 0
    · simp [hn] at hd
    · exact h _ (by rw [Nat.digits_eq_cons_digits_div (by decide) hn]; simp [hd])

private theorem digitBlock {k P L d H : ℕ} (hpos : 0 < P) (hl : L < P)
    (hd : d < 10) (eq : k = L + (d + 10*H)*P) : k/P%10=d := by
  rw [eq, Nat.mul_comm (d+10*H), Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hl]
  omega

/-- A first carry cannot repair the digit at position 2a when b=2a. -/
theorem doubled (a u : ℕ) (ha : 0 < a) :
    (1+10^a+10^(2*a)*(1+10*u))^3 / 10^(2*a) % 10 = 6 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  let A := 10^r
  have hA : 0 < A := by dsimp [A]; positivity
  have pa : (10:ℕ)^(r+1) = 10*A := pow_succ' _ _
  have p : 10^(2*(r+1)) = (10*A)^2 := by rw [Nat.mul_comm 2, pow_mul, pa]
  rw [p, pa]
  apply digitBlock (P:=(10*A)^2) (L:=1+30*A) (H:=
    3*u + A*(1 + 6*(1+10*u) + 30*A*(1+10*u)
      + 30*A*(1+10*A)*(1+10*u)^2 + 1000*A^3*(1+10*u)^3))
  · positivity
  · nlinarith [Nat.one_le_pow 2 A hA, Nat.mul_self_le_mul_self (show 1 ≤ A by omega),
      Nat.mul_le_mul_left A (show 1 ≤ A by omega)]
  · decide
  · ring

-- A = 10^a, B = 10^b. Separate A^3 at the target place A*B.
-- The first a digits of the tail q form lo, with 9*lo < A.
private theorem separatedBlock (A B L H D v q lo h u t : ℕ)
    (ha : 10 ≤ A) (hb : 10*A ≤ B) (ha' : A = 10*t) (hb' : B = 10*A*D)
    (hl : 10*L ≤ A*B) (hc : A^3 = L+10*(A*B)*H)
    (hq : q = 1+10*v) (hw : q = lo+A*(h+10*u)) (hx : 9*lo < A) (hd : h ≤ 1) :
    (1+A+B*q)^3 / (A*B) % 10 = 6+3*h := by
  apply digitBlock (L:=1+3*A+3*A^2+L+3*B*lo)
    (H:=H+3*u+6*v+3*t*q+3*(1+A)*D*q^2+D*B*q^3)
  · exact Nat.mul_pos (by omega) (by nlinarith)
  · have one : 1 ≤ A := by omega
    have aa := Nat.mul_le_mul_left A ha
    have ab := Nat.mul_le_mul_left A hb
    have ax := Nat.mul_le_mul_left B (Nat.le_of_lt hx)
    nlinarith only [one, aa, ab, ax, hl]
  · omega
  · calc
      _ = 1+3*A+3*A^2+A^3+3*B*q+6*A*B*q+3*A^2*B*q+
          3*(1+A)*B^2*q^2+B^3*q^3 := by ring
      _ = _ := by
        rw [hc, show 3*B*q = 3*B*(lo+A*(h+10*u)) by rw [← hw],
          show 6*A*B*q = 6*A*B*(1+10*v) by rw [← hq]]
        rw [show 3*A^2*B*q = 10*A*B*(3*t*q) by rw [ha']; ring,
          show 3*(1+A)*B^2*q^2 = 10*A*B*(3*(1+A)*D*q^2) by rw [hb']; ring,
          show B^3*q^3 = 10*A*B*(D*B*q^3) by rw [hb']; ring]
        ring

theorem separated (a b q lo h u : ℕ) (ha : 0<a) (hab : a<b) (hne : b ≠ 2*a)
    (hq : q%10=1) (hw : q=lo+10^a*(h+10*u)) (hx : 9*lo<10^a) (hd : h≤1) :
    (1+10^a+10^b*q)^3 / 10^(a+b) % 10 = 6+3*h := by
  have pa : (10:ℕ)^a = 10*10^(a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    exact pow_succ' _ _
  have pb : (10:ℕ)^b = 10*10^a*10^(b-a-1) := by
    rw [← pow_succ', ← pow_add, show (a+1)+(b-a-1)=b by omega]
  have bpos : 0 < (10:ℕ)^(b-a-1) := by positivity
  have asize : 10 ≤ (10:ℕ)^a := by simpa using Nat.pow_le_pow_right (n:=10) (by decide) (show 1≤a by omega)
  have bsize := Nat.le_mul_of_pos_right (10*10^a) bpos
  rw [← pb] at bsize
  have hv : q=1+10*(q/10) := by omega
  rw [pow_add]
  by_cases hlt : b<2*a
  · apply separatedBlock _ _ 0 (10^(2*a-b-1)) _ _ _ _ _ _ _ asize bsize pa pb (by simp) _ hv hw hx hd
    simp only [zero_add]
    rw [← pow_mul, ← pow_add, ← pow_succ', ← pow_add]
    congr 1
    omega
  · apply separatedBlock _ _ (10^(3*a)) 0 _ _ _ _ _ _ _ asize bsize pa pb _ _ hv hw hx hd
    · rw [← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp [← pow_mul, Nat.mul_comm a 3]

def Small (n : ℕ) := ∀ e : ℕ, n/10^e%10 ≤ 1

private theorem small_div (n i : ℕ) (h : Small n) : Small (n/10^i) := by
  intro j
  simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h (i+j)

private theorem low_bound (n a : ℕ) (h : Small n) : 9*(n%10^a)<10^a := by
  induction a with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    rw [pow_succ, Nat.mod_mul]
    have hd := h a
    nlinarith only [ih, Nat.mul_le_mul_left (10^a) hd]

private theorem small_window {a b q : ℕ} (ha : 0<a) (hab : a<b)
    (hq : q%10=1) (hs : Small q)
    (hc : ∀ d ∈ Nat.digits 10 ((1+10^a+10^b*q)^3), d≤3) : False := by
  by_cases hb : b=2*a
  · subst b
    have v := doubled a (q/10) ha
    rw [show 1+10*(q/10)=q by omega] at v
    have z := digitLimit hc (2*a)
    omega
  · let A := (10:ℕ)^a
    have decomp : q = q%A+A*(q/A%10+10*(q/A/10)) := by
      rw [Nat.mod_add_div, Nat.mod_add_div]
    have v := separated a b q (q%A) (q/A%10) (q/A/10) ha hab hb hq decomp
      (low_bound _ _ hs) (hs a)
    have z := digitLimit hc (a+b)
    omega

private theorem first_one (n : ℕ) (hn : 0<n) (h : Small n) :
    ∃ e q : ℕ, n=10^e*q ∧ q%10=1 ∧ Small q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : n%10=0
    · have hd : n = 10*(n/10) := by omega
      have hs := small_div n 1 h
      simp only [pow_one] at hs
      obtain ⟨e,q,eq,hq,hqs⟩ := ih (n/10) (by omega) (by omega) hs
      exact ⟨e+1,q,by rw [pow_succ',Nat.mul_assoc,← eq,← hd],hq,hqs⟩
    · have hx := h 0
      simp only [pow_zero,Nat.div_one] at hx
      exact ⟨0,n,by simp,by omega,h⟩

private theorem shifted {k j d : ℕ} (hk : 0 < k) (hd : d ≠ 0) :
    d ∈ Nat.digits 10 ((k*10^j)^3) ↔ d ∈ Nat.digits 10 (k^3) := by
  rw [show (k*10^j)^3 = 10^(j*3)*k^3 by rw [pow_mul]; ring,
    Nat.digits_base_pow_mul (by decide) (by positivity)]
  simp [hd]


private theorem split_one {n : ℕ} (hr : n%10=1) (hne : n≠1) (hs : Small n) :
    ∃ a q : ℕ, 0<a ∧ n=1+10^a*q ∧ q%10=1 ∧ Small q := by
  have hh : Small (n/10) := by simpa only [pow_one] using small_div n 1 hs
  obtain ⟨e,q,eq,hq,hqs⟩ := first_one (n/10) (by omega) hh
  refine ⟨e+1,q,by omega,?_,hq,hqs⟩
  rw [pow_succ',Nat.mul_assoc,← eq]
  omega

end CubeWindow

theorem OMA.solution : OMA.R_oeis_a278937_R3.H2 := by
  intro k hs low mem
  have hk : 0<k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at mem
  obtain ⟨i,n,eq,hn,hns⟩ := CubeWindow.first_one k hk hs
  have hnpos : 0<n := by omega
  have shift (d : ℕ) (hd : d≠0) : d ∈ Nat.digits 10 (k^3) ↔ d ∈ Nat.digits 10 (n^3) := by
    rw [eq,Nat.mul_comm (10^i) n,CubeWindow.shifted hnpos hd]
  have hn1 : n≠1 := by
    intro h
    have hh := (shift 3 (by decide)).1 mem
    rw [h] at hh
    contradiction
  obtain ⟨a,r,ha,er,hr,hrs⟩ := CubeWindow.split_one hn hn1 hns
  by_cases h : r=1
  · exact ⟨i,i+a,by omega,by rw [eq,er,h,pow_add]; ring⟩
  · obtain ⟨c,q,hc,ec,hq,hqs⟩ := CubeWindow.split_one hr h hrs
    have form : n=1+10^a+10^(a+c)*q := by rw [er,ec,pow_add]; ring
    exfalso
    apply CubeWindow.small_window ha (show a<a+c by omega) hq hqs
    intro d hd
    by_cases hz : d=0
    · omega
    · apply low d
      exact (shift d hz).2 (form ▸ hd)
