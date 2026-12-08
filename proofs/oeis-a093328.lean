import OMAStatements.S_oeis_a093328

namespace OMA.AuxPower

lemma small (k : ℕ) (n : ℤ) (hk : 0 < k) :
    ∃ a b : ℤ, (k : ℤ) ∣ a - 2*n*b ∧ 0 < a^2+6*b^2 ∧ a^2+6*b^2 < 5*k := by
  let A := Nat.sqrt (5*k/2)
  let B := Nat.sqrt (2*k/5)
  have hA := Nat.sqrt_le (5*k/2)
  have hB := Nat.sqrt_le (2*k/5)
  have hA' := Nat.lt_succ_sqrt (5*k/2)
  have hB' := Nat.lt_succ_sqrt (2*k/5)
  change A*A ≤ _ at hA
  change B*B ≤ _ at hB
  change _ < (A+1)*(A+1) at hA'
  change _ < (B+1)*(B+1) at hB'
  have hAB : k < (A+1)*(B+1) := by
    have h₁ : 5*k < 2*((A+1)*(A+1)) := by omega
    have h₂ : 2*k < 5*((B+1)*(B+1)) := by omega
    have h₃ := Nat.mul_lt_mul_of_lt_of_le h₁ h₂.le (by omega)
    by_contra! h
    have h' := Nat.mul_le_mul h h
    nlinarith only [h₃, h']
  let f : Fin (A+1) × Fin (B+1) → Fin k := fun p =>
    ⟨(((p.1.val : ℤ) - 2*n*p.2.val) % (k:ℤ)).toNat, by
      have h := Int.emod_lt_of_pos ((p.1.val : ℤ) - 2*n*p.2.val) (by omega : 0 < (k : ℤ))
      omega⟩
  have hf : ¬ Function.Injective f := by
    intro hi
    have h := Fintype.card_le_of_injective f hi
    simpa using (not_le_of_gt hAB) (by simpa using h)
  simp only [Function.Injective, not_forall, exists_prop] at hf
  obtain ⟨⟨i,j⟩, ⟨u,v⟩, h, hne⟩ := hf
  let a : ℤ := (i.val : ℤ) - u.val
  let b : ℤ := (j.val : ℤ) - v.val
  change (i,j) ≠ (u,v) at hne
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hne
    apply Prod.ext
    · apply Fin.ext
      change i.val = u.val
      dsimp [a] at hh
      omega
    · apply Fin.ext
      change j.val = v.val
      dsimp [b] at hh
      omega
  have hi := i.isLt
  have hj := j.isLt
  have hu := u.isLt
  have hv := v.isLt
  have ha₁ : -(A : ℤ) ≤ a := by dsimp [a]; omega
  have ha₂ : a ≤ A := by dsimp [a]; omega
  have hb₁ : -(B : ℤ) ≤ b := by dsimp [b]; omega
  have hb₂ : b ≤ B := by dsimp [b]; omega
  have ha : a^2 ≤ (A : ℤ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha₂) (by linarith : 0 ≤ (A : ℤ)+a)]
  have hb : b^2 ≤ (B : ℤ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb₂) (by linarith : 0 ≤ (B : ℤ)+b)]
  have h₁ : 2*(A : ℤ)^2 ≤ 5*k := by
    have : 2*(A*A) ≤ 5*k := by omega
    rw [pow_two]; exact_mod_cast this
  have h₂ : 5*(B : ℤ)^2 ≤ 2*k := by
    have : 5*(B*B) ≤ 2*k := by omega
    rw [pow_two]; exact_mod_cast this
  refine ⟨a,b,?_,?_,?_⟩
  · have he := congrArg Fin.val h
    change (((i.val : ℤ) - 2*n*j.val) % k).toNat = (((u.val : ℤ) - 2*n*v.val) % k).toNat at he
    have hi' := Int.emod_nonneg ((i.val : ℤ) - 2*n*j.val) (by omega : (k : ℤ) ≠ 0)
    have hu' := Int.emod_nonneg ((u.val : ℤ) - 2*n*v.val) (by omega : (k : ℤ) ≠ 0)
    have hm : ((i.val : ℤ) - 2*n*j.val) % k = ((u.val : ℤ) - 2*n*v.val) % k := by omega
    have hd := Int.modEq_iff_dvd.mp (show Int.ModEq k ((u.val : ℤ) - 2*n*v.val) ((i.val : ℤ) - 2*n*j.val) from hm.symm)
    convert hd using 1
    dsimp [a,b]
    ring
  · rcases hab with h|h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a]
  · nlinarith only [ha,hb,h₁,h₂, (show (0 : ℤ) < k by omega)]

lemma no_norm (x y k : ℤ) (h : (k : ZMod 8) = 3 ∨ (k : ZMod 8) = 5) : x^2+6*y^2 ≠ k := by
  intro he
  have H := congrArg (fun v : ℤ => (v : ZMod 8)) he
  push_cast at H
  rcases h with h|h <;> rw [h] at H <;>
    generalize (x : ZMod 8) = X at H <;> generalize (y : ZMod 8) = Y at H <;>
    fin_cases X <;> fin_cases Y <;> revert H <;> decide

lemma dvd_sq_case (p : ℕ) [Fact p.Prime] (x : ℤ) (h : (x : ZMod p)^2 = 0) : (p:ℤ) ∣ x := by
  rw [pow_two] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp ((mul_eq_zero.mp h).elim id id)

lemma even_x (x y s : ℤ) (h : x^2+6*y^2 = 2*s) : (2:ℤ) ∣ x := by
  have H := congrArg (fun v : ℤ => (v : ZMod 2)) h
  push_cast at H
  rw [show (6:ZMod 2)=0 by decide, show (2:ZMod 2)=0 by decide, zero_mul, add_zero, zero_mul] at H
  exact dvd_sq_case 2 x H

lemma three_x (x y s : ℤ) (h : x^2+6*y^2 = 3*s) : (3:ℤ) ∣ x := by
  have H := congrArg (fun v : ℤ => (v : ZMod 3)) h
  push_cast at H
  rw [show (6:ZMod 3)=0 by decide, show (3:ZMod 3)=0 by decide, zero_mul, add_zero, zero_mul] at H
  exact dvd_sq_case 3 x H

lemma represent (n : ℤ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (h : (k:ℤ)^m = 2*n^2+3) (h8 : (k : ZMod 8) = 3 ∨ (k : ZMod 8) = 5)
    (h2 : IsCoprime (k:ℤ) 2) (h3 : IsCoprime (k:ℤ) 3) :
    ∃ a b : ℤ, 2*a^2+3*b^2 = k ∧ (k:ℤ) ∣ a-n*b := by
  obtain ⟨x,y,hd,hpos,hlt⟩ := small k n hk
  have hdk : (k:ℤ) ∣ 2*n^2+3 := by rw [← h]; exact dvd_pow_self _ (by omega)
  have hN : (k:ℤ) ∣ x^2+6*y^2 := by
    have e : x^2+6*y^2 = (x-2*n*y)*(x+2*n*y)+2*(2*n^2+3)*y^2 := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdk _) _)
  obtain ⟨c,hc⟩ := hN
  have Hc : 0 < c ∧ c < 5 := by
    rw [hc] at hpos hlt
    have hk' : (0:ℤ) < k := by omega
    constructor
    · exact (mul_pos_iff_of_pos_left hk').mp hpos
    · by_contra! H
      have hz := mul_le_mul_of_nonneg_left H hk'.le
      linarith only [hz,hlt]
  obtain ⟨hc0,hc5⟩ := Hc
  have hh8 : ((k:ℤ) : ZMod 8) = 3 ∨ ((k:ℤ) : ZMod 8) = 5 := by simpa using h8
  interval_cases c
  · exfalso
    exact no_norm x y k hh8 (by simpa using hc)
  · have he : x^2+6*y^2 = 2*(k:ℤ) := by linarith only [hc]
    obtain ⟨a,ha⟩ := even_x x y k he
    refine ⟨a,y,?_,?_⟩
    · rw [ha] at hc; nlinarith only [hc]
    · rw [ha,show 2*a-2*n*y = (a-n*y)*2 by ring] at hd
      exact h2.dvd_of_dvd_mul_right hd
  · have he : x^2+6*y^2 = 3*(k:ℤ) := by linarith only [hc]
    obtain ⟨b,hb⟩ := three_x x y k he
    refine ⟨y,-b,?_,?_⟩
    · rw [hb] at hc; nlinarith only [hc]
    · have H : 3*(y+n*b) = n*(x-2*n*y)+(2*n^2+3)*y := by rw [hb]; ring
      have hd' : (k:ℤ) ∣ 3*(y+n*b) := by
        rw [H]; exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hdk _)
      rw [mul_comm] at hd'
      rw [show y-n*(-b) = y+n*b by ring]
      exact h3.dvd_of_dvd_mul_right hd'
  · exfalso
    have he : x^2+6*y^2 = 2*(2*(k:ℤ)) := by linarith only [hc]
    obtain ⟨a,ha⟩ := even_x x y _ he
    have he' : y^2+6*a^2 = 2*((k:ℤ)+2*a^2-y^2) := by
      rw [ha] at hc
      nlinarith only [hc]
    obtain ⟨b,hb⟩ := even_x y a _ he'
    apply no_norm a b k hh8
    rw [ha,hb] at hc
    nlinarith only [hc]

abbrev R := Zsqrtd (-6)

lemma re_mul (x y : R) : (x*y).re = x.re*y.re-6*x.im*y.im := by
  change x.re*y.re + -6*x.im*y.im = _
  ring

lemma im_mul (x y : R) : (x*y).im = x.re*y.im+x.im*y.re := rfl

def Q (x : R) : ℤ := x.re^2+6*x.im^2

lemma Q_mul (x y : R) : Q (x*y) = Q x * Q y := by
  simp only [Q,re_mul,im_mul]
  ring

lemma Q_pow (x : R) (r : ℕ) : Q (x^r) = Q x ^ r := by
  induction r with
  | zero => simp [Q]
  | succ r ih => rw [pow_succ, Q_mul, ih, pow_succ]

def z (a b : ℤ) : R := ⟨2*a,b⟩
def w (a b : ℤ) : R := ⟨2*a^2-3*b^2,2*a*b⟩

lemma im_dvd (a b : ℤ) (r : ℕ) : b ∣ (w a b ^ r).im := by
  induction r with
  | zero => exact dvd_zero b
  | succ r ih =>
    rw [pow_succ, im_mul]
    exact dvd_add (dvd_mul_left b _ |>.mul_left _) (dvd_mul_of_dvd_left ih _)

lemma one_le_sq (u : ℤ) (hne : u ≠ 0) : 1 ≤ u^2 := by
  rcases (show u ≤ -1 ∨ 1 ≤ u by omega) with h|h
  · nlinarith [mul_nonneg (show 0 ≤ -1-u by omega) (show 0 ≤ 1-u by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ u+1 by omega)]

lemma sign (u : ℤ) (h : u^2 = 1) : u = 1 ∨ u = -1 := by
  have H : (u-1)*(u+1)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp H with H|H
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

lemma extract (n a b : ℤ) (k r : ℕ) (hr : 0 < r)
    (he : (k:ℤ)^(2*r+1) = 2*n^2+3) (hn : 2*a^2+3*b^2 = k)
    (hd : (k:ℤ) ∣ a-n*b) : (b = 1 ∨ b = -1) ∧ (z a b*w a b^r).im^2 = 1 := by
  let x := z a b
  let y := w a b
  let v := x*y^r
  let M : ℕ := k^(2*r+1)
  have hM : (M:ℤ) = 2*n^2+3 := by exact_mod_cast he
  have hM0 : (M:ℤ) ≠ 0 := by nlinarith [sq_nonneg n]
  let E : R → ℤ := fun u => u.re-2*n*u.im
  have hm (u u' : R) : (E (u*u') : ZMod M) = (E u : ZMod M)*(E u' : ZMod M) := by
    have hcalc : E (u*u') = E u * E u' - (2*(M:ℤ))*u.im*u'.im := by
      simp only [E, re_mul, im_mul, hM]; ring
    rw [hcalc]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hp (j : ℕ) : (E (y^j) : ZMod M) = (E y : ZMod M)^j := by
    induction j with
    | zero => change ((1-2*n*0 : ℤ) : ZMod M) = _; simp
    | succ j ih => rw [pow_succ,hm,ih,pow_succ]
  obtain ⟨s,hs⟩ := hd
  have hd₁ : (k:ℤ) ∣ E x := by
    refine ⟨2*s,?_⟩
    change 2*a-2*n*b = _
    linarith only [hs]
  have hed : (k:ℤ)^2 ∣ (M:ℤ) := by
    have hh : 2 ≤ 2*r+1 := by omega
    rw [show (M:ℤ) = (k:ℤ)^(2*r+1) by exact_mod_cast (rfl : M = k^(2*r+1))]
    exact pow_dvd_pow _ hh
  have hd₂ : (k:ℤ)^2 ∣ E y := by
    have h' : E y = 2*(a-n*b)^2 -(M:ℤ)*b^2 := by
      change 2*a^2-3*b^2-2*n*(2*a*b) = _
      rw [hM]; ring
    rw [h',hs,mul_pow]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hed _)
  have hdv : (M:ℤ) ∣ E v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    change (E (x*y^r) : ZMod M) = 0
    rw [hm, hp, ← Int.cast_pow, ← Int.cast_mul]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr
    have H := mul_dvd_mul hd₁ (pow_dvd_pow_of_dvd hd₂ r)
    rw [← pow_mul, ← pow_succ'] at H
    exact_mod_cast H
  have hx : Q x = 2*k := by change (2*a)^2+6*b^2 = _; linarith only [hn]
  have hy : Q y = (k:ℤ)^2 := by
    rw [← hn]
    change (2*a^2-3*b^2)^2+6*(2*a*b)^2 = _
    ring
  have hv : Q v = 2*(M:ℤ) := by
    change Q (x*y^r) = _
    rw [Q_mul, Q_pow, hx, hy, ← pow_mul]
    push_cast [M]
    rw [pow_succ']
    ring
  obtain ⟨u,hu⟩ := hdv
  let I := v.im
  have H : v.re = 2*n*I+(M:ℤ)*u := by
    change v.re-2*n*I = _ at hu
    linarith only [hu]
  change v.re^2+6*I^2 = _ at hv
  rw [H] at hv
  have heq : (M:ℤ)*(2*(n*u+I)^2+3*u^2) = (M:ℤ)*2 := by
    calc
      _ = (2*n*I+(M:ℤ)*u)^2+6*I^2 := by rw [hM]; ring
      _ = _ := by rw [hv]; ring
  have hS := mul_left_cancel₀ hM0 heq
  have hu0 : u = 0 := by
    by_contra hne
    nlinarith [sq_nonneg (n*u+I), one_le_sq u hne]
  have hI : I^2 = 1 := by rw [hu0] at hS; nlinarith only [hS]
  have hD : b ∣ I := by
    change b ∣ (x*y^r).im
    rw [im_mul]
    exact dvd_add (dvd_mul_of_dvd_right (im_dvd a b r) _) (dvd_mul_right b _)
  obtain ⟨c,hc⟩ := hD
  have H' : b^2*c^2=1 := by rw [← mul_pow, ← hc,hI]
  have hc0 : c ≠ 0 := by intro hh; simp [hh] at H'
  have hb0 : b ≠ 0 := by intro hh; simp [hh] at H'
  have hh := mul_le_mul_of_nonneg_left (one_le_sq c hc0) (sq_nonneg b)
  have hb_le : b^2 ≤ 1 := by linarith only [hh,H']
  exact ⟨sign b (le_antisymm hb_le (one_le_sq b hb0)), hI⟩

lemma re_cube (x : R) : (x^3).re = x.re^3 - 18*x.re*x.im^2 := by
  rw [pow_succ, pow_succ, pow_one]
  simp only [re_mul, im_mul]
  ring

lemma im_cube (x : R) : (x^3).im = 3*x.im*(x.re^2-2*x.im^2) := by
  rw [pow_succ, pow_succ, pow_one]
  simp only [re_mul, im_mul]
  ring

lemma cast3_pow (x : R) (h : (x.re : ZMod 3) = 1) (t : ℕ) :
    ((x^t).re : ZMod 3) = 1 ∧ ((x^t).im : ZMod 3) = t*(x.im : ZMod 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, re_mul, im_mul]
    push_cast
    rw [ih.1, ih.2, h]
    constructor
    · rw [show (6 : ZMod 3) = 0 by decide]; ring
    · ring

lemma lift3_pow (x : R) (hr : (x.re : ZMod 3) = 1) (hi : (x.im : ZMod 3) ≠ 0)
    (t : ℕ) (ht : 0 < t) : ∃ (j : ℕ) (d c : ℤ), (d : ZMod 3) ≠ 0 ∧
    (x^t).im = 3^j*d ∧ (x^t).re = 1 + 3^(j+1)*c := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases em (3 ∣ t) with ⟨q,rfl⟩ | hn
    · have hq : 0 < q := by omega
      obtain ⟨j,d,c,hd,hI,hR⟩ := ih q (by omega) hq
      rw [mul_comm 3 q, pow_mul, re_cube, im_cube]
      let U := (x^q).re
      let V := (x^q).im
      change V = _ at hI
      change U = _ at hR
      change ∃ (j : ℕ) (d c : ℤ), (d : ZMod 3) ≠ 0 ∧
        3*V*(U^2-2*V^2) = 3^j*d ∧ U^3-18*U*V^2 = 1+3^(j+1)*c
      have hU : (U : ZMod 3) = 1 := (cast3_pow x hr q).1
      have hf : ((U^2-2*V^2 : ℤ) : ZMod 3) ≠ 0 := by
        push_cast
        rw [hU]
        generalize (V : ZMod 3) = y
        fin_cases y <;> decide
      let P : ℤ := 3^j
      refine ⟨j+1, d*(U^2-2*V^2), c*(1+3*P*c+3*P^2*c^2)-2*U*P*d^2, ?_, ?_, ?_⟩
      · push_cast
        exact mul_ne_zero hd (by push_cast at hf; exact hf)
      · rw [hI, pow_succ]
        ring
      · have hu : U = 1+3*P*c := by rw [hR, pow_succ]; dsimp [P]; ring
        have hv : V = P*d := hI
        rw [pow_succ _ (j+1), pow_succ _ j]
        change U^3 - 18*U*V^2 = 1 + P*3*3*(c*(1+3*P*c+3*P^2*c^2)-2*U*P*d^2)
        rw [hv, hu]
        ring
    · obtain ⟨hR,hI⟩ := cast3_pow x hr t
      have htd : (t : ZMod 3) ≠ 0 := by
        intro hh
        exact hn ((ZMod.natCast_eq_zero_iff t 3).mp hh)
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x^t).re - 1) 3).mp (by push_cast; rw [hR, sub_self])
      obtain ⟨c,hc⟩ := hd
      exact ⟨0,(x^t).im,c, by rw [hI]; exact mul_ne_zero htd hi, by simp, by norm_num; omega⟩

lemma avoid_one (x : R) (hr : (x.re : ZMod 3) = 1) (hi : (x.im : ZMod 3) ≠ 0)
    (a : ℤ) (ha : (a : ZMod 3) ≠ 0) (t : ℕ) (ht : 0 < t) :
    (x^t).re+2*a*(x^t).im ≠ 1 := by
  obtain ⟨j,d,c,hd,hI,hR⟩ := lift3_pow x hr hi t ht
  intro h
  rw [hI,hR,pow_succ] at h
  have hh : (3:ℤ)^j * (3*c+2*a*d) = 0 := by linear_combination h
  have he := (mul_eq_zero.mp hh).resolve_left (by positivity : (3:ℤ)^j ≠ 0)
  have hm := congrArg (fun u : ℤ => (u : ZMod 3)) he
  push_cast at hm
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add] at hm
  exact (mul_ne_zero (mul_ne_zero (by decide : (2:ZMod 3) ≠ 0) ha) hd) hm

lemma co_pr (p k : ℕ) (hp : p.Prime) (h : (k : ZMod p) ≠ 0) : IsCoprime (k:ℤ) (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change k.Coprime p
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact fun H => h ((ZMod.natCast_eq_zero_iff _ _).mpr H)

lemma residues (k n m : ℕ) (hm : 1 < m) (h : k^m = 2*n^2+3) :
    (k : ZMod 2) ≠ 0 ∧ (k : ZMod 3) ≠ 0 ∧
    ((k : ZMod 8) = 3 ∨ (k : ZMod 8) = 5) ∧ ∃ r : ℕ, 0 < r ∧ m = 2*r+1 := by
  have h₂ : (k : ZMod 2) ≠ 0 := by
    intro hh
    have H := congrArg (fun v : ℕ => (v : ZMod 2)) h
    push_cast at H
    rw [hh, zero_pow (by omega : m ≠ 0), show (2:ZMod 2)=0 by decide, zero_mul, zero_add] at H
    exact (by decide : (0:ZMod 2) ≠ 3) H
  have h₃ : (k : ZMod 3) ≠ 0 := by
    intro hh
    have H := congrArg (fun v : ℕ => (v : ZMod 3)) h
    push_cast at H
    rw [hh, zero_pow (by omega : m ≠ 0), show (3:ZMod 3)=0 by decide, add_zero, eq_comm] at H
    have hN : (n : ZMod 3)^2 = 0 := (mul_eq_zero.mp H).resolve_left (by decide)
    have hD := (ZMod.natCast_eq_zero_iff n 3).mp (by rw [pow_two] at hN; exact (mul_eq_zero.mp hN).elim id id)
    have hK := (ZMod.natCast_eq_zero_iff k 3).mp hh
    have h9 : 9 ∣ k^m := by
      have h' := pow_dvd_pow_of_dvd hK 2
      exact dvd_trans h' (pow_dvd_pow k (by omega : 2 ≤ m))
    obtain ⟨q,hq⟩ := hD
    obtain ⟨s,hs⟩ := h9
    rw [hq, mul_pow, hs] at h
    norm_num at h
    omega
  have hs : (k : ZMod 8)^2 = 1 := by
    have hk : ¬ 2 ∣ k := fun H => h₂ ((ZMod.natCast_eq_zero_iff k 2).mpr H)
    obtain ⟨j,hj⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
    rw [hj]
    push_cast
    generalize (j : ZMod 8) = J
    fin_cases J <;> decide
  have H := congrArg (fun v : ℕ => (v : ZMod 8)) h
  push_cast at H
  have hn8 : 2*(n : ZMod 8)^2+3 = 3 ∨ 2*(n : ZMod 8)^2+3 = 5 := by
    generalize (n : ZMod 8) = N
    fin_cases N <;> decide
  have hm₂ : ¬ 2 ∣ m := by
    rintro ⟨j,hj⟩
    rw [hj, pow_mul, hs, one_pow] at H
    rcases hn8 with h'|h' <;> rw [h'] at H <;> revert H <;> decide
  have hr : m = 2*(m/2)+1 := by omega
  refine ⟨h₂,h₃,?_,m/2,by omega,hr⟩
  rw [hr, pow_succ, pow_mul, hs, one_pow, one_mul] at H
  rwa [H]

lemma good8_pow (x : R) (hr : (x.re : ZMod 8) = 1) (hi : 2*(x.im : ZMod 8) = 0) (t : ℕ) :
    ((x^t).re : ZMod 8) = 1 ∧ 2*((x^t).im : ZMod 8) = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,re_mul,im_mul]
    push_cast
    rw [hr,ih.1]
    constructor
    · linear_combination -3*(x.im : ZMod 8)*ih.2
    · linear_combination hi+ih.2

lemma im_preserve (y x : R) (hr : (x.re : ZMod 8) = 1) (hi : 2*(x.im : ZMod 8) = 0)
    (d : ℤ) (hd : y.re = 2*d) : ((y*x).im : ZMod 8) = (y.im : ZMod 8) := by
  rw [im_mul,hd]
  push_cast
  rw [hr]
  linear_combination (d : ZMod 8)*hi

lemma wgood8 (a : ℤ) : (((w a 1)^2).re : ZMod 8) = 1 ∧ 2*(((w a 1)^2).im : ZMod 8) = 0 := by
  rw [pow_two,re_mul,im_mul]
  change (((2*a^2-3*1^2)*(2*a^2-3*1^2)-6*(2*a*1)*(2*a*1) : ℤ) : ZMod 8) = 1 ∧
    2*(((2*a^2-3*1^2)*(2*a*1)+(2*a*1)*(2*a^2-3*1^2) : ℤ) : ZMod 8) = 0
  push_cast
  generalize (a : ZMod 8) = A
  fin_cases A <;> decide

lemma wgood3 (a : ℤ) (ha : (a : ZMod 3) ≠ 0) :
    (((w a 1)^2).re : ZMod 3) = 1 ∧ (((w a 1)^2).im : ZMod 3) ≠ 0 := by
  rw [pow_two,re_mul,im_mul]
  change (((2*a^2-3*1^2)*(2*a^2-3*1^2)-6*(2*a*1)*(2*a*1) : ℤ) : ZMod 3) = 1 ∧
    (((2*a^2-3*1^2)*(2*a*1)+(2*a*1)*(2*a^2-3*1^2) : ℤ) : ZMod 3) ≠ 0
  push_cast
  generalize (a : ZMod 3) = A at ha ⊢
  fin_cases A
  · exact False.elim (ha rfl)
  · decide
  · decide

lemma odd_im (a : ℤ) : ((z a 1*w a 1).im : ZMod 8) ≠ 1 ∧ ((z a 1*w a 1).im : ZMod 8) ≠ -1 := by
  rw [im_mul]
  change (((2*a*(2*a*1)+1*(2*a^2-3*1^2) : ℤ) : ZMod 8)) ≠ 1 ∧
    (((2*a*(2*a*1)+1*(2*a^2-3*1^2) : ℤ) : ZMod 8)) ≠ -1
  push_cast
  generalize (a : ZMod 8) = A
  fin_cases A <;> decide

lemma even_re (a : ℤ) : ∃ d, (z a 1*w a 1).re = 2*d := by
  refine ⟨a*(2*a^2-9),?_⟩
  rw [re_mul]
  change 2*a*(2*a^2-3*1^2)-6*1*(2*a*1) = _
  ring

lemma impossible_im (a : ℤ) (ha : (a : ZMod 3) ≠ 0) (r : ℕ) (hr : 0 < r) :
    (z a 1*(w a 1)^r).im^2 ≠ 1 := by
  intro h
  rcases em (2 ∣ r) with ⟨t,rfl⟩|hn
  · have ht : 0 < t := by omega
    rw [pow_mul] at h
    obtain ⟨hR,hI⟩ := good8_pow _ (wgood8 a).1 (wgood8 a).2 t
    have H8 := im_preserve (z a 1) _ hR hI a rfl
    have I : (z a 1*((w a 1)^2)^t).im = 1 := by
      rcases sign _ h with H|H
      · exact H
      · rw [H] at H8
        exact False.elim ((by decide : ((-1:ℤ):ZMod 8) ≠ 1) H8)
    rw [im_mul] at I
    change 2*a*(((w a 1)^2)^t).im + 1*(((w a 1)^2)^t).re = 1 at I
    apply avoid_one _ (wgood3 a ha).1 (wgood3 a ha).2 a ha t ht
    simpa [add_comm] using I
  · let t := r/2
    have ht : r = 2*t+1 := by dsimp [t]; omega
    rw [ht, pow_succ' (w a 1) (2*t), pow_mul (w a 1) 2 t, ← mul_assoc] at h
    obtain ⟨hR,hI⟩ := good8_pow _ (wgood8 a).1 (wgood8 a).2 t
    obtain ⟨d,hd⟩ := even_re a
    have H := im_preserve (z a 1*w a 1) _ hR hI d hd
    rcases sign _ h with hh|hh
    · rw [hh, Int.cast_one] at H
      exact (odd_im a).1 H.symm
    · rw [hh, Int.cast_neg, Int.cast_one] at H
      exact (odd_im a).2 H.symm

end OMA.AuxPower

open OMA.AuxPower

theorem OMA.solution : type_of% @OMA.S_oeis_a093328.main := by
  intro n h
  obtain ⟨k,m,hk,hm,he⟩ := h
  change k^m = 2*n^2+3 at he
  obtain ⟨h2,h3,h8,r,hr,rfl⟩ := residues k n m hm he
  have he' : (k:ℤ)^(2*r+1) = 2*(n:ℤ)^2+3 := by exact_mod_cast he
  obtain ⟨a,b,hn,hd⟩ := represent n k (2*r+1) (by omega) (by omega) he' h8
    (co_pr 2 k (by decide) h2) (co_pr 3 k (by decide) h3)
  have ha : (a : ZMod 3) ≠ 0 := by
    intro ha
    have H := congrArg (fun v : ℤ => (v : ZMod 3)) hn
    push_cast at H
    rw [ha, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at H
    exact h3 H.symm
  obtain ⟨hb,hi⟩ := extract n a b k r hr he' hn hd
  rcases hb with rfl | hb
  · exact impossible_im a ha r hr hi
  · rw [hb] at hi
    have hz : z a (-1) = -z (-a) 1 := by
      apply Zsqrtd.ext <;> simp [z]
    have hw : w a (-1) = w (-a) 1 := by
      apply Zsqrtd.ext <;> simp [w] <;> ring
    rw [hz, hw, neg_mul, Zsqrtd.im_neg, neg_sq] at hi
    exact impossible_im (-a) (by simpa using ha) r hr hi