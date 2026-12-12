import OMAReductions.R_oeis_a192993_R3

/-!
# At most five decimal square cuts

Credit: @para1lel. The ordering, normalization and squeeze lemmas below
are adapted from @OnyxZeroCool's reduction oeis-a192993.R3, PR #259899.

Two same-parity initial cuts would violate the squeeze on the last three,
so an early suffix root r has odd square width. Then v_p(N) ≤ 2 v_p(r)
for p = 2,5 since the other summand has odd valuation. For each p we can
align the last three roots up to signs modulo p^m after scaling by 2r,
where m is the third-last width. Some pair has compatible signs for both
primes. This contradicts the strengthened prefix jump with constant 4.
-/

namespace SixCuts
open OMA.S_oeis_a192993 OMA.R_oeis_a192993_R3.SquareCuts

private abbrev w (r : ℕ) := (Nat.digits 10 (r^2)).length
private def Cut (N r : ℕ) := 0 < r ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(w r) + r^2 = N

-- The two inequalities from the last three suffixes, with integer exponents.
private lemma squeeze {m n l x y z : ℕ} (hm : 0 < m) (mn : m < n) (nl : n < l)
    (xy : x < y) (yz : y < z) (px : ¬10 ∣ x)
    (fy : y^2 < 10^n) (fz : z^2 < 10^l)
    (a : 10^m ∣ y^2-x^2) (b : 10^n ∣ z^2-y^2) : 4*m < 3*l+4 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le mn.le
  have P := product_bound (c:=c) hm xy yz px a (by rwa [← hc])
  rw [← hc] at P
  have f : 10*y^2 < 10^l := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show n+1 ≤ l by omega)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left fy (by decide)).trans_le q
  have lo (i j : ℕ) : 10^(10*i+3*j) ≤ (10^i * 2^j)^10 := by
    rw [pow_add, mul_pow, mul_comm 10 i, pow_mul, pow_mul, ← pow_mul 2, mul_comm j, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  have f1 : 10*m+3*n < 10*(l+1) := by
    apply Nat.lt_of_not_ge
    intro he
    have q := Nat.pow_le_pow_right (by decide : 0<10) he
    rw [mul_comm 10 (l+1), pow_mul] at q
    have r : 10^m * 2^n < 10^(l+1) := by
      rw [pow_succ]
      nlinarith [P.1, sq_nonneg ((3:ℤ)*y-z)]
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left r (by decide : 10 ≠ 0))) (q.trans (lo m n))
  have small : (10^m*2^m)^2 ≤ 256 * 10^(n+l) := by
    calc
      _ ≤ (4*((y+z)*(x+y)))^2 := Nat.pow_le_pow_left P.2 _
      _ ≤ (4*((2*z)*(2*y)))^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) _
      _ = 256*(y^2*z^2) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fy.le fz.le)
  have f2 : 10*m+3*m < 13 + (n+l)*5 := by
    have q : 10^(10*m+3*m) < 10^(13+(n+l)*5) := calc
      _ ≤ (10^m*2^m)^10 := lo m m
      _ = ((10^m*2^m)^2)^5 := by rw [← pow_mul]
      _ ≤ (256*10^(n+l))^5 := Nat.pow_le_pow_left small _
      _ < _ := by
        rw [mul_pow, pow_add 10 13, pow_mul]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    exact lt_of_not_ge fun h => (Nat.not_le_of_lt q) (Nat.pow_le_pow_right (by decide) h)
  omega

private lemma fit (x : ℕ) : x^2 < 10^(w x) :=
  Nat.lt_base_pow_length_digits (by decide)

private lemma residue {N x : ℕ} (hx : Cut N x) : N % 10^(w x) = x^2 := by
  obtain ⟨_, a, _, rfl⟩ := hx
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (fit x)]

private lemma increasing {N x y : ℕ} (hx : Cut N x) (hy : Cut N y) (lt : x < y) :
    w x < w y := by
  have e := Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left lt.le 2)
  change w x ≤ w y at e
  apply lt_of_le_of_ne e
  intro eq
  have t := residue hx
  rw [eq, residue hy] at t
  exact (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne t.symm

private lemma below {N x : ℕ} (hx : Cut N x) : 10^(w x) ≤ N := by
  obtain ⟨_, a, ha, rfl⟩ := hx
  have t : 1 ≤ a^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact le_add_right (by simpa using Nat.mul_le_mul_right (10^(w x)) t)

-- When two widths have equal parity, the next larger square forces a gap.
private lemma jump {N x y : ℕ} (hx : Cut N x) (hy : Cut N y)
    (lt : w x < w y) (hp : w x % 2 = w y % 2) :
    4*N * 10^(w x) < (10^(w y))^2 := by
  let k := (w y - w x)/2
  have eq : w y = 2*k + w x := by dsimp [k]; omega
  obtain ⟨_,a,ha,ea⟩ := hx
  obtain ⟨_,d,hd,ed⟩ := hy
  have xy : x^2 < y^2 := by
    by_contra! h
    have H := Nat.le_length_digits_le 10 _ _ h
    exact (Nat.not_le_of_lt lt) H
  have e : (d * 10^k)^2 * 10^(w x) + y^2 = N := by
    rw [eq,pow_add] at ed
    convert ed using 1
    ring
  have r : d * 10^k < a := by
    by_contra! h
    have t := Nat.mul_le_mul_right (10^(w x)) (Nat.pow_le_pow_left h 2)
    omega
  have top : a^2 < (d * 10^k)^2 + (10^k)^2 := by
    by_contra! h
    have t := Nat.mul_le_mul_right (10^(w x)) h
    rw [add_mul] at t
    have f := fit y
    rw [eq,pow_add,mul_comm 2 k,pow_mul] at f
    omega
  have ltD : 2*d < 10^k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (10^k) h, Nat.pow_le_pow_left (show d*10^k+1 ≤ a by omega) 2]
  have hb : 4 * (d^2 + 1) ≤ (10^k)^2 := by
    nlinarith [Nat.pow_le_pow_left (show 2*d+1 ≤ 10^k by omega) 2]
  have small : 4*N < (10^k)^2 * 10^(w y) := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hb)
    rw [← ed]
    linarith [fit y]
  refine (Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < 10^(w x))).trans_eq ?_
  rw [eq, pow_add, mul_comm 2 k, pow_mul]
  ring

private lemma triples {N x y z : ℕ} (hx : Cut N x) (hy : Cut N y) (hz : Cut N z)
    (xy : x < y) (yz : y < z) : 4*N * 10^(w x) < (10^(w z))^2 := by
  have i := increasing hx hy xy
  have j := increasing hy hz yz
  by_cases a : w x % 2 = w y % 2
  · exact (jump hx hy i a).trans_le
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) j.le) 2)
  by_cases b : w x % 2 = w z % 2
  · exact jump hx hz (i.trans j) b
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 10) i.le)).trans_lt
    (jump hy hz j (by omega))

private lemma width_gap {N x y L : ℕ} (low : 10^L ≤ N)
    (h : 4*N * 10^x < (10^y)^2) : L + x < 2*y := by
  by_contra! bad
  have t := Nat.pow_le_pow_right (by decide : 0 < 10) bad
  rw [pow_add, mul_comm 2 y, pow_mul] at t
  exact (not_le_of_gt h) (t.trans (Nat.mul_le_mul_right _ (by omega)))

private lemma width_pos {N x : ℕ} (h : Cut N x) : 0 < w x := by
  by_contra! hz
  have t := fit x
  rw [show w x = 0 by omega, pow_zero] at t
  have := Nat.pow_pos h.1 (n:=2)
  omega

private lemma divides {N x y : ℕ} (hx : Cut N x) (hy : Cut N y) (lt : x < y) :
    10^(w x) ∣ y^2 - x^2 := by
  have h : y^2 ≡ x^2 [MOD 10^(w x)] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (fit x), ← residue hy,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (increasing hx hy lt).le), residue hx]
  exact h.symm.dvd'

-- If the suffix root ends in 0, the entire number ends in 00. Every other
-- admissible suffix then has a root ending in 0 too. Remove these two digits.
private lemma dropZeros {N x : ℕ} (hx : Cut N x) (h : 10 ∣ x) :
    (0 < (x/10) ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 ((x/10)^2)).length) + (x/10)^2 = (N/100)) ∧ 100 ∣ N := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨hu,a,ha,e⟩ := hx
  have up : 0 < u := by omega
  have len : (Nat.digits 10 ((10*u)^2)).length = 2+w u := by
    rw [mul_pow,Nat.digits_base_pow_mul (by decide : 1<10) (by positivity : 0<u^2)]
    simp [w]
    omega
  change a^2 * 10^((Nat.digits 10 ((10*u)^2)).length) + (10*u)^2 = N at e
  rw [len, pow_add, mul_pow] at e
  have eq : N = (a^2 * 10^(w u) + u^2)*100 := by rw [← e]; ring
  rw [eq, Nat.mul_div_left _ (by decide : 0<100), Nat.mul_div_cancel_left _ (by decide : 0<10)]
  exact ⟨⟨up,a,ha,rfl⟩, dvd_mul_left _ _⟩

private lemma ordered {N k : ℕ} (hk : 0 < k) (many : k ≤ ways N) :
    ∃ r : Fin k → ℕ, StrictMono r ∧ ∀ i, Cut N (r i) := by
  classical
  let S : Set (ℕ × ℕ) := {t | 0 < t.1 ∧ 0 < t.2 ∧
    t.1^2 * 10^((Nat.digits 10 (t.2^2)).length) + t.2^2 = N}
  change k ≤ S.ncard at many
  have inj : Set.InjOn Prod.snd S := by
    rintro ⟨a,x⟩ ⟨_,_,e⟩ ⟨d,y⟩ ⟨_,_,f⟩ eq
    change x = y at eq
    subst y
    have h := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^(w x))
      (Nat.add_right_cancel (e.trans f.symm))
    change a^2=d^2 at h
    have : a = d := by nlinarith
    rw [this]
  have finite := (Set.finite_of_ncard_pos (show S.ncard > 0 by omega)).image Prod.snd
  rw [← inj.ncard_image, Set.ncard_eq_toFinset_card _ finite] at many
  let f := finite.toFinset.orderEmbOfCardLe (show k ≤ finite.toFinset.card from many)
  refine ⟨f, f.strictMono, ?_⟩
  intro i
  have mem : f i ∈ Prod.snd '' S := finite.mem_toFinset.mp
    (Finset.orderEmbOfCardLe_mem _ _ i)
  obtain ⟨⟨a,x⟩,⟨ha,hx,e⟩,eq⟩ := mem
  rw [← eq]
  exact ⟨hx,a,ha,e⟩

private lemma valuation_le {N r p : ℕ} (hp : p.Prime) (hv : Nat.factorization 10 p = 1)
    (hr : Cut N r) (odd : w r % 2 = 1) :
    ¬p^(2*r.factorization p+1) ∣ N := by
  obtain ⟨hr,a,ha,rfl⟩ := hr
  have eq : (a^2 * 10^(w r)).factorization p = 2*a.factorization p + w r := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, hv]
    simp
  have b : (r^2).factorization p = 2*r.factorization p := by
    simp [Nat.factorization_pow]
  intro h
  have hlow : p^(2*r.factorization p) ∣ a^2 * 10^(w r) + r^2 :=
    (pow_dvd_pow p (Nat.le_succ _)).trans h
  have hr0 : r^2 ≠ 0 := by positivity
  have ha0 : a^2 * 10^(w r) ≠ 0 := by positivity
  have h1 := (Nat.dvd_add_left (show p^(2*r.factorization p) ∣ r^2 from
    (hp.pow_dvd_iff_le_factorization hr0).mpr b.ge)).mp hlow
  rw [hp.pow_dvd_iff_le_factorization ha0,eq] at h1
  have h2 : p^(2*r.factorization p+1) ∣ a^2 * 10^(w r) :=
    (hp.pow_dvd_iff_le_factorization ha0).mpr (by omega)
  have h3 := (Nat.dvd_add_right h2).mp h
  rw [hp.pow_dvd_iff_le_factorization hr0,b] at h3
  omega

-- If both factors were too small p-adically, both would be divisible by
-- p^(v_p(2r)+1), forcing x to be more divisible by p than r is.
private lemma align {N r p x y m : ℕ} (hp : p.Prime) (hv : Nat.factorization 10 p = 1)
    (hr : Cut N r) (odd : w r % 2 = 1) (hx : Cut N x) (hy : Cut N y)
    (xy : x < y) (hm : m ≤ w x) (pt : p ∣ 10) :
    p^m ∣ 2*r*(y-x) ∨ p^m ∣ 2*r*(y+x) := by
  have hh := ((pow_dvd_pow_of_dvd pt m).trans (pow_dvd_pow 10 hm)).trans (divides hx hy xy)
  rw [Nat.sq_sub_sq, mul_comm] at hh
  have hd : y-x ≠ 0 := by omega
  have hs : y+x ≠ 0 := by omega
  have hr0 := hr.1.ne'
  have hr2 : 2*r ≠ 0 := by positivity
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hd hs), Nat.factorization_mul hd hs,
    Finsupp.add_apply] at hh
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hr2 hd),
    hp.pow_dvd_iff_le_factorization (mul_ne_zero hr2 hs),
    Nat.factorization_mul hr2 hd, Nat.factorization_mul hr2 hs,
    Finsupp.add_apply, Finsupp.add_apply]
  by_contra! h
  let k := (2*r).factorization p + 1
  have h1 := (hp.pow_dvd_iff_le_factorization hd).mpr (show k ≤ (y-x).factorization p by
    dsimp [k]; omega)
  have h2 := (hp.pow_dvd_iff_le_factorization hs).mpr (show k ≤ (y+x).factorization p by
    dsimp [k]; omega)
  have h3 : p^k ∣ 2*x := by simpa only [show y+x-(y-x)=2*x by omega] using Nat.dvd_sub h2 h1
  have hx0 := hx.1.ne'
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hx0),
    Nat.factorization_mul (by decide) hx0, Finsupp.add_apply] at h3
  have hk : k = Nat.factorization 2 p + r.factorization p + 1 := by
    simp only [k,Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hr0,Finsupp.add_apply]
  have hsuff : p^(2*r.factorization p+1) ∣ x^2 := by
    rw [hp.pow_dvd_iff_le_factorization (by positivity), Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    omega
  apply valuation_le hp hv hr odd
  obtain ⟨_,a,_,e⟩ := hx
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd pt _).trans
    (pow_dvd_pow 10 (by dsimp [k] at hk; omega))) _) hsuff

-- If each pair slopes in opposite directions for 2 and 5, subtract
-- two relations with the same sign or add two with different signs.
private lemma compatible {A B c x y z : ℕ} (xy : x < y) (yz : y < z)
    (hc : 0 < c)
    (hxy : A ∣ c*(y-x) ∨ A ∣ c*(y+x)) (gxy : B ∣ c*(y-x) ∨ B ∣ c*(y+x))
    (hxz : A ∣ c*(z-x) ∨ A ∣ c*(z+x)) (gxz : B ∣ c*(z-x) ∨ B ∣ c*(z+x))
    (h : A.Coprime B) : A*B ≤ c*(z+y) := by
  have both {t : ℕ} (t0 : 0 < t) (ts : t ≤ z+y) (a : A ∣ c*t) (b : B ∣ c*t) :
      A*B ≤ c*(z+y) :=
    (Nat.le_of_dvd (Nat.mul_pos hc t0) (h.mul_dvd_of_dvd_of_dvd a b)).trans
      (Nat.mul_le_mul_left _ ts)
  have split {t : ℕ} (ht : x < t) (hs : t ≤ z)
      (f : A ∣ c*(t-x) ∨ A ∣ c*(t+x)) (g : B ∣ c*(t-x) ∨ B ∣ c*(t+x)) :
      A*B ≤ c*(z+y) ∨ (A ∣ c*(t-x) ∧ B ∣ c*(t+x)) ∨ (A ∣ c*(t+x) ∧ B ∣ c*(t-x)) := by
    rcases f with f | f <;> rcases g with g | g
    · exact .inl (both (by omega) (by omega) f g)
    · exact .inr (.inl ⟨f,g⟩)
    · exact .inr (.inr ⟨f,g⟩)
    · exact .inl (both (by omega) (by omega) f g)
  have sub {p a b : ℕ} (ha : p ∣ c*a) (hb : p ∣ c*b) (eq : a-b = z-y) : p ∣ c*(z-y) := by
    rw [← eq, Nat.mul_sub]
    exact Nat.dvd_sub ha hb
  have add {p a b : ℕ} (ha : p ∣ c*a) (hb : p ∣ c*b) (eq : a+b = z+y) : p ∣ c*(z+y) := by
    rw [← eq, Nat.mul_add]
    exact dvd_add ha hb
  rcases split xy yz.le hxy gxy with doneY | fy
  · exact doneY
  rcases split (xy.trans yz) le_rfl hxz gxz with doneZ | fz
  · exact doneZ
  rcases fy with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases fz with ⟨u,v⟩ | ⟨u,v⟩
  · exact both (by omega) (by omega) (sub u a (by omega)) (sub v b (by omega))
  · exact both (by omega) le_rfl (add u a (by omega)) (add v b (by omega))
  · exact both (by omega) le_rfl (add u a (by omega)) (add v b (by omega))
  · exact both (by omega) (by omega) (sub u a (by omega)) (sub v b (by omega))

private lemma suffix_bound {N r x y z : ℕ} (hr : Cut N r) (odd : w r % 2 = 1)
    (hx : Cut N x) (hy : Cut N y) (hz : Cut N z) (xy : x < y) (yz : y < z) :
    (10^(w x))^2 < 4*N * 10^(w r) := by
  have h2 : Nat.factorization 10 2 = 1 := by
    rw [show (10:ℕ) = 2*5 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 5)]
  have h5 : Nat.factorization 10 5 = 1 := by
    rw [show (10:ℕ) = 2*5 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, (show Nat.Prime 5 by decide).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2)]
  have a {t : ℕ} := align (y := t) (m := w x) Nat.prime_two h2 hr odd hx
  have b {t : ℕ} := align (y := t) (m := w x) (show Nat.Prime 5 by decide) h5 hr odd hx
  have h := compatible xy yz (Nat.mul_pos (by decide : 0<2) hr.1)
    (a hy xy le_rfl (by decide)) (b hy xy le_rfl (by decide))
    (a hz (xy.trans yz) le_rfl (by decide)) (b hz (xy.trans yz) le_rfl (by decide))
    ((show Nat.Coprime 2 5 by decide).pow _ _)
  rw [← mul_pow] at h
  have lim : 10*y^2 < 10^(w z) := by
    have q := Nat.pow_le_pow_right (by decide : 0<10)
      (show w y + 1 ≤ w z from increasing hy hz yz)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left (fit y) (by decide)).trans_le q
  have sm : (z+y)^2 ≤ N := by
    obtain ⟨_,d,hd,ed⟩ := hz
    have h1 := Nat.mul_le_mul_right (10^(w z)) (show 1 ≤ d^2 by nlinarith)
    nlinarith [fit z, sq_nonneg ((z:ℤ)-3*y)]
  have pos := lt_of_lt_of_le (by positivity : 0 < 10^(w z)) (below hz)
  calc
    _ ≤ (2*r*(z+y))^2 := Nat.pow_le_pow_left h 2
    _ = 4 * (z+y)^2 * r^2 := by ring
    _ ≤ 4*N * r^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sm)
    _ < _ := Nat.mul_lt_mul_of_pos_left (fit r) (by positivity)

private lemma noSix (N : ℕ) (r : Fin 6 → ℕ) (inc : StrictMono r)
    (cut : ∀ i, Cut N (r i)) : False := by
  by_cases hp : 10 ∣ r 3
  · have h100 := (dropZeros (cut 3) hp).2
    have div (i : Fin 6) : 10 ∣ r i := by
      have hN : 10 ∣ N := (by decide : 10 ∣ 100).trans h100
      have e := (cut i).2.choose_spec.2
      have d := dvd_mul_of_dvd_right (dvd_pow_self 10 (width_pos (cut i)).ne')
        ((cut i).2.choose^2)
      have dd : 10 ∣ (r i)^2 := (Nat.dvd_add_right d).mp (e.symm ▸ hN)
      have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans dd)
      have h5 := (show Nat.Prime 5 by decide).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans dd)
      omega
    have Npos := lt_of_lt_of_le (by positivity : 0 < 10^(w (r 3))) (below (cut 3))
    exact noSix (N/100) (fun i => r i / 10)
      (by intro i j ij; dsimp; have := inc ij; have := div i; have := div j; omega)
      (fun i => (dropZeros (cut i) (div i)).1)
  have ab : r 0 < r 1 := inc (by decide)
  have bc : r 1 < r 2 := inc (by decide)
  have cd : r 2 < r 3 := inc (by decide)
  have de : r 3 < r 4 := inc (by decide)
  have ef : r 4 < r 5 := inc (by decide)
  have jump13 := triples (cut 1) (cut 2) (cut 3) bc cd
  have iw := increasing (cut 0) (cut 1) ab
  have diff : w (r 0) % 2 ≠ w (r 1) % 2 := by
    intro same
    have low := below (cut 5)
    have s1 := width_gap low (jump (cut 0) (cut 1) iw same)
    have s2 := width_gap low jump13
    have positive := width_pos (cut 0)
    have edge := squeeze (width_pos (cut 3)) (increasing (cut 3) (cut 4) de)
      (increasing (cut 4) (cut 5) ef) de ef hp (fit _) (fit _)
      (divides (cut 3) (cut 4) de) (divides (cut 4) (cut 5) ef)
    omega
  by_cases odd : w (r 1) % 2 = 1
  · exact (not_lt_of_ge jump13.le) (suffix_bound (cut 1) odd (cut 3) (cut 4) (cut 5) de ef)
  have bound := suffix_bound (cut 0) (by omega) (cut 3) (cut 4) (cut 5) de ef
  exact (not_lt_of_ge jump13.le) (bound.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) iw.le)))
termination_by N
decreasing_by exact Nat.div_lt_self Npos (by decide)

end SixCuts

open SixCuts

theorem OMA.solution : OMA.R_oeis_a192993_R3.H4 := by
  intro N _ six
  obtain ⟨r,inc,cut⟩ := ordered (N := N) (k := 6) (by decide) six.ge
  exact noSix N r inc cut

