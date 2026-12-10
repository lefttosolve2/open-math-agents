import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# Ternary digits along geometric progressions

For a unit x and a multiplier K congruent to 1 modulo 3, the first nontrivial
ternary digit of K−1 identifies one position where x, xK, xK² have all three
digits. For the digit zero, the starting value must reach the inspected place.
-/

namespace TernaryPowerProgressions

private theorem digit_of_quotient {x k t : ℕ} (hd : x / 3^k % 3 = t)
    (hs : t ≠ 0 ∨ 3^k ≤ x) : t ∈ Nat.digits 3 x := by
  induction k generalizing x with
  | zero =>
    have hx : 0 < x := by
      by_contra! z
      have : x = 0 := by omega
      simp [this] at hd hs
      omega
    rw [Nat.digits_def' (by decide) hx]
    simp only [pow_zero, Nat.div_one] at hd
    rw [←hd]
    exact List.mem_cons_self
  | succ k ih =>
    have hx : 0 < x := by
      by_contra! z
      have : x = 0 := by omega
      simp [this] at hd hs
      omega
    rw [Nat.digits_def' (by decide) hx]
    apply List.mem_cons_of_mem
    apply ih
    · simpa only [Nat.div_div_eq_div_mul, ←pow_succ'] using hd
    · exact hs.imp_right fun le => (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ] using le)

private theorem cycle_mod_three {b s h t : ℕ} (hn : s%3 ≠ 0) (hh : h%3=s%3) (ht : t<3) :
    b%3=t ∨ (b+s)%3=t ∨ (b+s+h)%3=t := by
  have check : ∀ b s t : Fin 3, s.val ≠ 0 → b.val=t.val ∨ (b.val+s.val)%3=t.val ∨ (b.val+s.val+s.val)%3=t.val := by decide
  have v := check ⟨b%3,Nat.mod_lt _ (by decide)⟩ ⟨s%3,Nat.mod_lt _ (by decide)⟩ ⟨t,ht⟩ hn
  have first := Nat.add_mod b s 3
  have second : (b+s+h)%3 = (b%3+s%3+s%3)%3 := by
    rw [Nat.add_mod (b+s) h, first, hh, Nat.mod_add_mod]
  rw [second,first]
  exact v

theorem geometric_digit_cycle {x K t : ℕ} (hx : ¬ 3 ∣ x) (hK : 1 < K)
    (hmod : K%3=1) (ht : t<3)
    (size : t ≠ 0 ∨ 3^((K-1).factorization 3) ≤ x) :
    t ∈ Nat.digits 3 x ∨ t ∈ Nat.digits 3 (x*K) ∨ t ∈ Nat.digits 3 (x*K^2) := by
  let k := (K-1).factorization 3
  let M := 3^k
  let c := (K-1) / M
  have hm : 0 < M := Nat.pow_pos (by decide)
  have hk : M*c = K-1 := Nat.ordProj_mul_ordCompl_eq_self (K-1) 3
  have hc : ¬3∣c := Nat.not_dvd_ordCompl (by decide) (show K-1≠0 by omega)
  have fac : K = 1+M*c := by omega
  have one (w : ℕ) : w*K/M = w/M + c*w := by
    have h : w*K = w+M*(c*w) := by
      rw [fac]
      ring
    rw [h, Nat.add_mul_div_left _ _ hm]
  have ss : (c*x)%3≠0 := by
    intro z
    exact (Nat.prime_three.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr z)).elim hc hx
  have same : (c*(x*K))%3=(c*x)%3 := by
    rw [←Nat.mul_assoc, Nat.mul_mod, hmod, Nat.mul_one, Nat.mod_mod]
  have cyc := cycle_mod_three (b:=x/M) ss same ht
  obtain c0 | c1 | c2 := cyc
  · exact Or.inl (digit_of_quotient (k:=k) c0 size)
  · rw [←one] at c1
    exact Or.inr (Or.inl (digit_of_quotient (k:=k) c1 (size.imp_right fun h => h.trans (Nat.le_mul_of_pos_right _ (by omega)))))
  · rw [←one x, ←one (x*K)] at c2
    rw [mul_assoc, ←pow_two] at c2
    exact Or.inr (Or.inr (digit_of_quotient (k:=k) c2 (size.imp_right fun h => h.trans (Nat.le_mul_of_pos_right _ (by positivity)))))

/-- Every ternary digit occurs somewhere in three powers with even exponent step,
provided the inspected digit is present if the target digit is zero. -/
theorem power_digit_cycle {n s t : ℕ} (hs : 0 < s) (ht : t < 3)
    (size : t ≠ 0 ∨ 3*3^(s.factorization 3) ≤ 2^n) :
    t ∈ Nat.digits 3 (2^n) ∨ t ∈ Nat.digits 3 (2^(n+2*s)) ∨
      t ∈ Nat.digits 3 (2^(n+4*s)) := by
  have pos4 : 1 < 4^s := Nat.one_lt_pow hs.ne' (by decide)
  have lte := padicValNat.pow_sub_pow (p:=3) (by decide) (x:=4) (y:=1) (by decide) (by decide) (by decide) hs.ne'
  have expo : (4^s-1).factorization 3 = 1+s.factorization 3 := by
    simpa [Nat.factorization_def _ Nat.prime_three, padicValNat.self] using lte
  have hr : (4^s)%3=1 := by
    simpa [Nat.ModEq] using (Nat.ModEq.pow s (by decide : 4 ≡ 1 [MOD 3]))
  have v := geometric_digit_cycle (x:=2^n) (K:=4^s) (t:=t)
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)) pos4 hr ht
    (size.imp_right fun z => by rwa [expo, pow_add, pow_one])
  have p2 : 2^(2*s) = 4^s := by rw [pow_mul]; rfl
  have p4 : 2^(4*s) = (4^s)^2 := by rw [←p2, ←pow_mul]; congr 1; ring
  simpa [pow_add,p2,p4] using v

/-- Neither the exponents omitting 1 nor those omitting 2 contain a three-term
arithmetic progression of positive common difference. -/
theorem nonzero_digit_three {n d t : ℕ} (hd : 0 < d) (ht : 0 < t) (ht3 : t < 3) :
    t ∈ Nat.digits 3 (2^n) ∨ t ∈ Nat.digits 3 (2^(n+d)) ∨ t ∈ Nat.digits 3 (2^(n+2*d)) := by
  rcases Nat.even_or_odd d with ⟨s, rfl⟩ | ⟨s,rfl⟩
  · convert power_digit_cycle (n:=n) (s:=s) (t:=t) (by omega) ht3 (Or.inl ht.ne') using 1; ring_nf
  have not_three : (2^n)%3 ≠ 0 := fun z =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr z))
  have base : 4^s % 3 = 1 := by
    simpa [Nat.ModEq] using (Nat.ModEq.pow s (by decide : 4 ≡ 1 [MOD 3]))
  have next : (2^(n+(2*s+1)))%3 = ((2^n)%3*2)%3 := by
    rw [pow_add, pow_succ, pow_mul, show (2:ℕ)^2=4 by decide, Nat.mul_mod (2^n),
      Nat.mul_mod (4^s), base]
  have residues : (2^n)%3=t ∨ ((2^n)%3*2)%3=t := by
    have low := Nat.mod_lt (2^n) (by decide : 0<3)
    omega
  rcases residues with a | b
  · left; apply digit_of_quotient (k:=0) _ (Or.inl ht.ne'); simpa using a
  · right; left; apply digit_of_quotient (k:=0) _ (Or.inl ht.ne'); simpa [next] using b

theorem zero_among_four_even_step (n : ℕ) {s : ℕ} (hs : 0 < s) :
    ∃ j < 4, 0 ∈ Nat.digits 3 (2^(n+j*(2*s))) := by
  have hk := Nat.ordProj_le 3 hs.ne'
  have growth (a : ℕ) (ha : 0<a) : 3*a ≤ 4^a := by
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases h : a=0
      · subst a; decide
      have := ih (by omega)
      rw [pow_succ]
      omega
  have e : 3*3^(s.factorization 3) ≤ 2^(n+2*s) := calc
    _ ≤ 3*s := Nat.mul_le_mul_left _ hk
    _ ≤ 4^s := growth s hs
    _ ≤ 2^(n+2*s) := by
      rw [pow_add,pow_mul, show (2:ℕ)^2=4 by decide]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain h | h | h := power_digit_cycle (n:=n+2*s) (s:=s) (t:=0) hs (by decide) (Or.inr e)
  · exact ⟨1,by decide,by simpa using h⟩
  · exact ⟨2,by decide,by convert h using 1; ring_nf⟩
  · exact ⟨3,by decide,by convert h using 1; ring_nf⟩

private theorem zero_free_head_tail {x : ℕ} (hx : 0<x) (hz : 0 ∉ Nat.digits 3 x) :
    x%3≠0 ∧ 0∉Nat.digits 3 (x/3) := by
  rwa [Nat.digits_def' (by decide) hx, List.mem_cons, not_or, eq_comm] at hz

/-- Away from the units digit, two complementary zero-free ternary expansions
have only ones in every position present in the shorter of the two numbers. -/
private theorem complementary_repunits (k : ℕ) {x y : ℕ} (small : x<3^k) (le : x≤y)
    (dvd : 3^k ∣ x+y+1) (xz : 0∉Nat.digits 3 x) (yz : 0∉Nat.digits 3 y) :
    ∃ e : ℕ, 2*x+1 = 3^e := by
  induction k generalizing x y with
  | zero => exact ⟨0,by simp at small; omega⟩
  | succ k ih =>
    by_cases hx : x=0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨xd,xt⟩ := zero_free_head_tail (by omega : 0<x) xz
    obtain ⟨yd,yt⟩ := zero_free_head_tail (by omega : 0<y) yz
    have three : 3 ∣ x+y+1 := (dvd_pow_self 3 (by omega : k+1≠0)).trans dvd
    have v := Nat.dvd_iff_mod_eq_zero.mp three
    have digits : x%3=1 ∧ y%3=1 := by omega
    have recdvd : 3^k ∣ x/3+y/3+1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
      rwa [←pow_succ', show 3*(x/3+y/3+1) = x+y+1 by omega]
    have recsmall : x/3 < 3^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using small)
    obtain ⟨e,he⟩ := ih recsmall (Nat.div_le_div_right le) recdvd xt yt
    exact ⟨e+1, by rw [pow_succ]; omega⟩

private theorem complementary_endpoint {k x y : ℕ} (hk : 0 < k) (hx : 0 < x) (lt : x<3^k)
    (le : x≤y) (dvd : 3^k ∣ x+y) (xz : 0∉Nat.digits 3 x) (yz : 0∉Nat.digits 3 y) :
    ∃ e : ℕ, 2*x+1=3^e ∨ 2*x=3^e+1 := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨xd,xt⟩ := zero_free_head_tail hx xz
    obtain ⟨yd,yt⟩ := zero_free_head_tail (by omega : 0<y) yz
    have three : 3 ∣ x+y := (dvd_pow_self 3 (by omega : k+1≠0)).trans dvd
    have v := Nat.dvd_iff_mod_eq_zero.mp three
    have digits : x%3+y%3 = 3 := by omega
    have recdvd : 3^k ∣ x/3+y/3+1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
      rwa [←pow_succ', show 3*(x/3+y/3+1) = x+y by omega]
    have recsmall := (Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr (show x < 3^k*3 by simpa [pow_succ] using lt)
    obtain ⟨e,he⟩ := complementary_repunits k recsmall (Nat.div_le_div_right le) recdvd xt yt
    exact ⟨e+1, by rw [pow_succ]; omega⟩

private theorem power_not_near_repunit {n e : ℕ} (hn : 3≤n) :
    ¬(2*2^n+1=3^e ∨ 2*2^n=3^e+1) := by
  have rp (k : ℕ) : 3^k%80 ∈ ([1,3,9,27]:List ℕ) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have lp (k : ℕ) (h : 3≤k) : (2*2^k)%80 ∈ ([16,32,64,48]:List ℕ) := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ, ←Nat.mul_assoc, Nat.mul_mod]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have a := rp e
  have b := lp n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
  omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
/-- Seven low digits suffice for the three small starting powers and all odd steps. -/
private theorem first_three_certificate : ∀ n : Fin 3, ∀ u : Fin 729,
    ∃ j : Fin 4, ∃ i : Fin 7, (2^n.val*(3*u.val+2)^(j.val+1)) / 3^i.val % 3 = 0 := by decide +kernel

private theorem first_three_start {n d : ℕ} (hn : n ≤ 2) (hd : 0<d) (odd : Odd d) (other : n ≠ 0 ∨ d ≠ 1) :
    ∃ j < 5, 0 ∈ Nat.digits 3 (2^(n+j*d)) := by
  by_cases small : d<10
  · have finite : ∀ n : Fin 3, ∀ d : Fin 10, 0<d.val → (n.val≠0 ∨ d.val≠1) → ∃ j : Fin 5, 0 ∈ Nat.digits 3 (2^(n.val+j.val*d.val)) := by decide
    obtain ⟨j,h⟩ := finite ⟨n,by omega⟩ ⟨d,small⟩ hd other
    exact ⟨j.val, j.isLt, h⟩
  let K := 2^d
  have residue : K%3=2 := by
    obtain ⟨s,rfl⟩ := odd
    have four : 4^s%3=1 := by simpa [Nat.ModEq] using (Nat.ModEq.pow s (by decide : 4 ≡ 1 [MOD 3]))
    dsimp only [K]
    rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide,Nat.mul_mod _ 2, four]
  let u := K%2187 / 3
  have hu : u<729 := by dsimp only [u]; omega
  have z : K%2187=3*u+2 := by
    have rem : (K%2187)%3=2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣2187)]
    dsimp only [u]
    omega
  obtain ⟨j,i,h⟩ := first_three_certificate ⟨n,by omega⟩ ⟨u,hu⟩
  change 2^n*(3*u+2)^(j.val+1)/3^i.val%3=0 at h
  have cong : K ≡ 3*u+2 [MOD 2187] := by rw [←z]; exact (Nat.mod_modEq _ _).symm
  have lift := (Nat.ModEq.refl (2^n)).mul (cong.pow (j.val+1))
  have divisor : 3^(i.val+1) ∣ 2187 := by
    change 3^(i.val+1) ∣ 3^7
    exact pow_dvd_pow _ i.isLt
  have lower := lift.of_dvd divisor
  change _ % (3^(i.val+1)) = _ % (3^(i.val+1)) at lower
  rw [pow_succ 3 i.val] at lower
  have digit := congrArg (fun z : ℕ => z / 3^i.val) lower
  simp only [Nat.mod_mul_right_div_self] at digit
  have equiv : 2^(n+(j.val+1)*d) = 2^n*K^(j.val+1) := by
    rw [pow_add, Nat.mul_comm (j.val+1) d, pow_mul]
  refine ⟨j.val+1,by have := j.isLt; omega, digit_of_quotient (k:=i.val) ?_ (Or.inr ?_)⟩
  · simpa only [equiv] using digit.trans h
  · have lb : d ≤ (j.val+1)*d := Nat.le_mul_of_pos_left d (Nat.succ_pos j.val)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ n+(j.val+1)*d by omega)
    have lim := Nat.pow_le_pow_right (by decide : 0<3) (show i.val≤6 by have := i.isLt; omega)
    omega

/-- Every five-term progression beyond the initial progression has a ternary zero. -/
theorem zero_among_five (n : ℕ) {d : ℕ} (hd : 0 < d) (other : n ≠ 0 ∨ d ≠ 1) :
    ∃ j < 5, 0 ∈ Nat.digits 3 (2^(n+j*d)) := by
  rcases Nat.even_or_odd d with ⟨s,rfl⟩ | odd
  · obtain ⟨j,hj,h⟩ := zero_among_four_even_step n (s:=s) (by omega)
    exact ⟨j,by omega,by convert h using 1; ring_nf⟩
  by_cases size : 3*3^(d.factorization 3) ≤ 2^n
  · obtain h|h|h := power_digit_cycle (n:=n) (s:=d) (t:=0) hd (by decide) (Or.inr size)
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨4,by decide,h⟩
  by_cases small : n≤2
  · exact first_three_start small hd odd other
  by_contra! miss
  have xz : 0 ∉ Nat.digits 3 (2^n) := by simpa using miss 0 (by decide)
  have yz : 0 ∉ Nat.digits 3 (2^n*2^d) := by simpa [pow_add] using miss 1 (by decide)
  have lte := padicValNat.pow_add_pow (p:=3) (by decide) (x:=2) (y:=1) (by decide) (by decide) odd
  have exponent : (2^d+1).factorization 3 = 1+d.factorization 3 := by
    simpa [Nat.factorization_def _ Nat.prime_three, padicValNat.self] using lte
  have dv := Nat.ordProj_dvd (2^d+1) 3
  rw [exponent] at dv
  have dvsum : 3^(1+d.factorization 3) ∣ (2^n + 2^n*2^d) := by
    rw [show 2^n+2^n*2^d=2^n*(2^d+1) by ring]
    exact dvd_mul_of_dvd_right dv _
  have strict : 2^n < 3^(1+d.factorization 3) := by simpa [pow_add,pow_one] using lt_of_not_ge size
  have le : 2^n ≤ 2^n*2^d := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨e,he⟩ := complementary_endpoint (k:=1+d.factorization 3) (by omega) (by positivity) strict le dvsum xz yz
  exact power_not_near_repunit (by omega) he

theorem five_initial_zero_free : ∀ j < 5, 0 ∉ Nat.digits 3 (2^j) := by decide


/-- The first five exponents form the only five-term zero-free arithmetic progression. -/
theorem five_zero_free_iff (n : ℕ) {d : ℕ} (hd : 0<d) :
    (∀ j < 5, 0 ∉ Nat.digits 3 (2^(n+j*d))) ↔ n=0 ∧ d=1 := by
  constructor
  · intro avoid
    by_contra! h
    obtain ⟨j,hj,hit⟩ := zero_among_five n hd (by omega)
    exact avoid j hj hit
  · rintro ⟨rfl,rfl⟩ j hj
    simpa using five_initial_zero_free j hj

/-- Length six forces a zero, and the five initial exponents show that the bound is sharp. -/
theorem zero_among_six (n : ℕ) {d : ℕ} (hd : 0<d) :
    ∃ j < 6, 0 ∈ Nat.digits 3 (2^(n+j*d)) := by
  by_cases h : n=0 ∧ d=1
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨5,by decide,by decide⟩
  obtain ⟨j,hj,hit⟩ := zero_among_five n hd (by omega)
  exact ⟨j,by omega,hit⟩

end TernaryPowerProgressions
