import OMAStatements.S_oeis_a389354

-- Reduction oeis-a389354.R2 of A389354: a(n) = (A388289(n)^2 - 1)/(3*2^5), for n >= 1.
-- Credit: @Aranduil
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a389354_R2


open OMA.S_oeis_a389354

/- Two different normalized triples with the same maximum give two positive
   representations of its fourth power by a single quadratic form. The product
   of their contents is divisible by the square of the maximum. It suffices to
   bound the content of each individual representation, separately for the
   odd and even Markoff numbers. -/

def H1 : Prop :=
  ∀ m : ℕ, IsMarkoffNumber m → 5 ≤ m → Odd m →
    ∀ x y : ℤ, 0 < x → 0 < y →
      x ^ 2 + y ^ 2 + 3 * (m : ℤ) * x * y = (m : ℤ) ^ 4 → Int.gcd x y < m

def H2 : Prop :=
  ∀ m : ℕ, IsMarkoffNumber m → 5 ≤ m → Even m →
    ∀ x y : ℤ, 0 < x → 0 < y →
      x ^ 2 + y ^ 2 + 3 * (m : ℤ) * x * y = (m : ℤ) ^ 4 → Int.gcd x y < m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/wp-uniqueness-conjecture-for-markov-numbers.R1.lean#L63-L168 (via LTS Wiki)
-- The normalization predicate has been expanded in the first lemma.
lemma markov_lt_of_gt_two {a b c : ℕ} (hc : 2 < c) (h : 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    b < c := by
  obtain ⟨ha, hab, hbc, heq⟩ := h
  by_contra hnot
  have hbeq : b = c := by omega
  rw [hbeq] at heq hab
  by_cases ha1 : a = 1
  · subst ha1
    nlinarith
  · have ha2 : 2 ≤ a := by omega
    have hsq : a ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hab 2
    nlinarith

lemma markov_sq_add_lt {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) : x ^ 2 + y ^ 2 < z ^ 2 := by
  by_contra! hle
  by_cases hx1 : x = 1
  · subst hx1
    have hy1 : y ≤ z - 1 := by omega
    have hsq : y ^ 2 ≤ (z - 1) ^ 2 := Nat.pow_le_pow_left hy1 2
    nlinarith
  · have hx2 : 2 ≤ x := by omega
    have h3 : 3 * x * y * z ≥ 6 * y * z := by nlinarith
    have h4 : 6 * y * z > 6 * y ^ 2 := by nlinarith
    have h5 : 3 * (x ^ 2 + y ^ 2) ≤ 6 * y ^ 2 := by nlinarith
    nlinarith

lemma markov_coprime_aux :
    ∀ s x y z : ℕ, x + y + z = s → 0 < x → 0 < y → 0 < z →
      x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
      x.Coprime y ∧ y.Coprime z ∧ x.Coprime z := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have sorted : ∀ x y z : ℕ, x + y + z = s → 0 < x → x ≤ y → y ≤ z →
        x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
        x.Coprime y ∧ y.Coprime z ∧ x.Coprime z := by
      intro x y z hs hx hxy hyz heq
      by_cases hxz : z ≤ 2
      · have hz12 : z = 1 ∨ z = 2 := by omega
        rcases hz12 with rfl | rfl
        · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by omega
          decide
        · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by
            interval_cases y <;> interval_cases x <;> omega
          decide
      · have hlt : y < z := markov_lt_of_gt_two (by omega) ⟨hx, hxy, hyz, heq⟩
        have hsq : x ^ 2 + y ^ 2 < z ^ 2 := markov_sq_add_lt hx hxy hlt heq
        have h3xy : z < 3 * x * y := by nlinarith
        let z' := 3 * x * y - z
        have hz'pos : 0 < z' := by dsimp [z']; omega
        have hzz' : z * z' = x ^ 2 + y ^ 2 := by
          dsimp [z']
          rw [Nat.mul_sub_left_distrib]
          have hz2 : z * z = z ^ 2 := (sq z).symm
          have h3 : z * (3 * x * y) = 3 * x * y * z := by ring
          omega
        have hz'lt : z' < z := by nlinarith
        have heq' : x ^ 2 + y ^ 2 + z' ^ 2 = 3 * x * y * z' := by
          zify [show z ≤ 3 * x * y by omega]
          nlinarith
        have hsum : x + y + z' < s := by omega
        obtain ⟨hcxy, hcyz', hcxz'⟩ := ih (x + y + z') hsum x y z' rfl hx (by omega) hz'pos heq'
        have hsumz : z + z' = 3 * x * y := by dsimp [z']; omega
        have hcxz : x.Coprime z := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have hd1 : x.gcd z ∣ x := Nat.gcd_dvd_left x z
          have hd2 : x.gcd z ∣ z := Nat.gcd_dvd_right x z
          have hdz' : x.gcd z ∣ z' := by
            have hm : x.gcd z ∣ 3 * x * y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 3) y
            rw [← hsumz] at hm
            exact (Nat.dvd_add_right hd2).mp hm
          have hd := Nat.dvd_gcd hd1 hdz'
          rw [Nat.coprime_iff_gcd_eq_one.mp hcxz'] at hd
          exact hne (Nat.eq_one_of_dvd_one hd)
        have hcyz : y.Coprime z := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have hd1 : y.gcd z ∣ y := Nat.gcd_dvd_left y z
          have hd2 : y.gcd z ∣ z := Nat.gcd_dvd_right y z
          have hdz' : y.gcd z ∣ z' := by
            have hm : y.gcd z ∣ 3 * x * y := dvd_mul_of_dvd_right hd1 (3 * x)
            rw [← hsumz] at hm
            exact (Nat.dvd_add_right hd2).mp hm
          have hd := Nat.dvd_gcd hd1 hdz'
          rw [Nat.coprime_iff_gcd_eq_one.mp hcyz'] at hd
          exact hne (Nat.eq_one_of_dvd_one hd)
        exact ⟨hcxy, hcyz, hcxz⟩
    intro x y z hs hx hy hz heq
    rcases lt_or_ge x y with hxy | hyx <;>
      rcases lt_or_ge y z with hyz | hzy <;>
      rcases lt_or_ge x z with hxz | hzx
    · exact sorted x y z hs hx hxy.le hyz.le heq
    · omega
    · have h := sorted x z y (by omega) hx hxz.le hzy (by linarith)
      exact ⟨h.2.2, h.2.1.symm, h.1⟩
    · have h := sorted z x y (by omega) hz hzx hxy.le (by linarith)
      exact ⟨h.2.1, h.2.2.symm, h.1.symm⟩
    · have h := sorted y x z (by omega) hy hyx hxz.le (by linarith)
      exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · have h := sorted y z x (by omega) hy hyz.le hzx (by linarith)
      exact ⟨h.2.2.symm, h.1, h.2.1.symm⟩
    · omega
    · have h := sorted z y x (by omega) hz hzy hyx (by linarith)
      exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

lemma form_identity (m : ℕ) (X Y : ℤ) :
    Fp m X Y = Y ^ 2 + (Y-X) ^ 2 - 3 * (m : ℤ) * Y * (Y-X) := by
  unfold Fp b
  ring

lemma ordered {a b m : ℕ} (hm : 5 ≤ m) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ m)
    (he : a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m) :
    ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ Fp m p.1 p.2 = -(m : ℤ) ^ 2 ∧
      p.1 < 0 ∧ 1 ≤ p.2 ∧ p.2 - p.1 < (m : ℤ) := by
  have hb' := markov_lt_of_gt_two (by omega : 2 < m) (a := a) (b := b) ⟨ha, hab, hb, he⟩
  have hco := (markov_coprime_aux _ a b m rfl ha (by omega) (by omega) he).1
  have hlt : a < b := by
    by_contra! h
    have e : a = b := by omega
    subst b
    have ha1 : a = 1 := by simpa [Nat.Coprime] using hco
    subst a
    nlinarith
  refine ⟨((a : ℤ) - b, (a : ℤ)), ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨u,v,huv⟩ := hco.isCoprime
    refine ⟨-v, u+v, ?_⟩
    linear_combination huv
  · rw [form_identity]
    zify at he
    linear_combination he
  all_goals omega

lemma proper_exists (m : ℕ) (h : IsMarkoffNumber m) (hm : 5 ≤ m) :
    ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ Fp m p.1 p.2 = -(m : ℤ) ^ 2 ∧
      p.1 < 0 ∧ 1 ≤ p.2 ∧ p.2 - p.1 < (m : ℤ) := by
  obtain ⟨a,b,ha,hb,ham,hbm,e⟩ := h
  rcases le_total a b with hab | hba
  · exact ordered hm ha hab hbm e
  · exact ordered hm hb hba ham (by linarith)

lemma content_product {m x y z w : ℤ}
    (hxz : m ^ 2 ∣ x*z) (hxw : m ^ 2 ∣ x*w)
    (hyz : m ^ 2 ∣ y*z) (hyw : m ^ 2 ∣ y*w) :
    m ^ 2 ∣ (Int.gcd x y : ℤ) * (Int.gcd z w : ℤ) := by
  rw [Int.gcd_eq_gcd_ab, Int.gcd_eq_gcd_ab]
  obtain ⟨r, hr⟩ := hxz
  obtain ⟨s, hs⟩ := hxw
  obtain ⟨t, ht⟩ := hyz
  obtain ⟨u, hu⟩ := hyw
  refine ⟨r * x.gcdA y * z.gcdA w + s * x.gcdA y * z.gcdB w +
    t * x.gcdB y * z.gcdA w + u * x.gcdB y * z.gcdB w, ?_⟩
  linear_combination x.gcdA y * z.gcdA w * hr + x.gcdA y * z.gcdB w * hs +
    x.gcdB y * z.gcdA w * ht + x.gcdB y * z.gcdB w * hu

lemma product_identity (a b c d m : ℤ)
    (h : a^2+b^2+m^2=3*a*b*m) (g : c^2+d^2+m^2=3*c*d*m) :
    (b*c-a*d)*(b*d-a*c)=m^2*(a*b-c*d) := by
  linear_combination c*d*h - a*b*g

lemma composition (a b c d m : ℤ)
    (h : a^2+b^2+m^2=3*a*b*m) (g : c^2+d^2+m^2=3*c*d*m) :
    (b*c-a*d)^2 + (3*m*a*d-a*c-b*d)^2 +
      3*m*(b*c-a*d)*(3*m*a*d-a*c-b*d) = m^4 := by
  calc
    _ = (a^2+b^2-3*a*b*m)*(c^2+d^2-3*c*d*m) := by ring
    _ = m^4 := by
      rw [show a^2+b^2-3*a*b*m = -(m^2) by linarith,
          show c^2+d^2-3*c*d*m = -(m^2) by linarith]
      ring

lemma positive_partner {a b c d m : ℤ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hb : b < m) (hc : c < m) (hm : 0 < m) :
    0 < 3*m*a*d-a*c-b*d := by
  have ha' : 0 < a := by omega
  have hd' : 0 < d := by omega
  have h₁ : a*c < a*m := by gcongr
  have h₂ : b*d < m*d := by gcongr
  have h₃ : a*m ≤ a*m*d := le_mul_of_one_le_right (by positivity) hd
  have h₄ : m*d ≤ m*d*a := le_mul_of_one_le_right (by positivity) ha
  linarith [show 0 < m*a*d by positivity]

lemma positive_gcd {x y : ℤ} (h : 0 < x) : 0 < Int.gcd x y := by
  by_contra! e
  have hd := Int.gcd_dvd_left x y
  rw [show Int.gcd x y = 0 by omega] at hd
  simp at hd
  omega

lemma no_crossing {m : ℕ} (hm : 5 ≤ m)
    (bound : ∀ x y : ℤ, 0 < x → 0 < y →
      x ^ 2 + y ^ 2 + 3 * (m : ℤ) * x * y = (m : ℤ) ^ 4 → Int.gcd x y < m)
    {a b c d : ℤ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hc : 1 ≤ c) (hcd : c < d) (hd : d < m)
    (h : a^2+b^2+(m:ℤ)^2=3*a*b*m) (g : c^2+d^2+(m:ℤ)^2=3*c*d*m) :
    b*c ≤ a*d := by
  by_contra! hne
  let M := (m : ℤ)
  have hM : 0 < M := by dsimp [M]; omega
  let x := b*c-a*d
  let y := 3*M*a*d-a*c-b*d
  let z := b*d-a*c
  let w := 3*M*a*c-a*d-b*c
  have hx : 0 < x := sub_pos.mpr hne
  have hz : 0 < z := by
    apply sub_pos.mpr
    have hc' : 0 < c := by omega
    have ha' : 0 < a := by omega
    gcongr
  have hy : 0 < y := positive_partner ha (by omega : 1 ≤ d) hb (by omega : c < (m:ℤ)) hM
  have hw : 0 < w := positive_partner ha hc hb hd hM
  have small := bound x y hx hy (composition a b c d M h g)
  have small' := bound z w hz hw (composition a b d c M h (by dsimp [M]; linarith))
  have hdvd : M^2 ∣ (Int.gcd x y : ℤ) * (Int.gcd z w : ℤ) := by
    apply content_product
    · exact ⟨a*b-c*d, product_identity a b c d M h g⟩
    · refine ⟨c^2-a^2, ?_⟩
      dsimp [x,w,M]
      linear_combination a^2*g - c^2*h
    · refine ⟨d^2-a^2, ?_⟩
      dsimp [y,z,M]
      linear_combination a^2*g - d^2*h
    · refine ⟨3*M*a^2-c*d-a*b, ?_⟩
      dsimp [y,w,M]
      linear_combination c*d*h + (a*b-3*(m:ℤ)*a^2)*g
  have hnat : m^2 ∣ Int.gcd x y * Int.gcd z w := by
    unfold M at hdvd
    exact_mod_cast hdvd
  have hp := Nat.mul_pos (positive_gcd (y := y) hx) (positive_gcd (y := w) hz)
  have hge := Nat.le_of_dvd hp hnat
  rw [sq] at hge
  exact (not_lt_of_ge hge) (Nat.mul_lt_mul_of_lt_of_lt small small')

lemma eq_of_cross {a b c d m : ℤ} (hm : 0 < m) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (h : a^2+b^2+m^2=3*a*b*m) (g : c^2+d^2+m^2=3*c*d*m)
    (e : b*c = a*d) (hb : 0 < b) : a = c ∧ b = d := by
  have hp := product_identity a b c d m h g
  rw [e, sub_self, zero_mul] at hp
  have he := (mul_eq_zero.mp hp.symm).resolve_left (by positivity)
  have hsq : b*(a^2-c^2) = 0 := by linear_combination a*he - c*e
  have hac : a = c := by
    have := (mul_eq_zero.mp hsq).resolve_left hb.ne'
    nlinarith
  subst c
  rw [mul_comm] at e
  exact ⟨rfl, mul_left_cancel₀ (by omega : a ≠ 0) e⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389354.main := by
  intro h₁ h₂ m h hm
  have bound : ∀ x y : ℤ, 0 < x → 0 < y →
      x ^ 2 + y ^ 2 + 3 * (m : ℤ) * x * y = (m : ℤ) ^ 4 → Int.gcd x y < m := by
    rcases Nat.even_or_odd m with he | ho
    · exact h₂ m h hm he
    · exact h₁ m h hm ho
  obtain ⟨⟨X,Y⟩,hp⟩ := proper_exists m h hm
  refine ⟨(X,Y),hp,?_⟩
  rintro ⟨U,V⟩ hq
  obtain ⟨_,hf,hx,hy,hxy⟩ := hp
  obtain ⟨_,hf',hu,hv,huv⟩ := hq
  dsimp only at hf hx hy hxy hf' hu hv huv
  rw [form_identity] at hf hf'
  have e : Y^2+(Y-X)^2+(m:ℤ)^2=3*Y*(Y-X)*m := by linarith
  have e' : V^2+(V-U)^2+(m:ℤ)^2=3*V*(V-U)*m := by linarith
  have h₃ := no_crossing hm bound hy (by omega) hxy hv (by omega) huv e e'
  have h₄ := no_crossing hm bound hv (by omega) huv hy (by omega) hxy e' e
  have hc : (Y-X)*V = Y*(V-U) := by linarith
  obtain ⟨hY,hX⟩ := eq_of_cross (by omega) hy hv e e' hc (by omega)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end OMA.R_oeis_a389354_R2
