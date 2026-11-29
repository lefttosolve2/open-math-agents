import OMAStatements.S_oeis_a052210

namespace OMA.S_oeis_a052210

private lemma cube_div (k c : ℤ) :
    k^3 = (k+c)*(k^2-c*k+c^2)-c^3 := by ring

private lemma scale_self {s t : ℤ} (hs : 0 < s) :
    atScale (s^3) s t ↔ s^2-s < t ∧ t ≤ s^2 := by
  have h₁ : s*t ≤ s^3 ↔ t ≤ s^2 := by
    rw [show s^3 = s*s^2 by ring, mul_le_mul_iff_right₀ hs]
  have h₂ : s^3 < (s+1)*t ↔ s^2-s < t := by
    have hpos : 0 < s+1 := by omega
    constructor
    · intro h
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn hpos.le
      nlinarith
    · intro h
      have := mul_le_mul_of_nonneg_left (show s^2-s+1 ≤ t by omega) hpos.le
      nlinarith
  exact and_comm.trans (and_congr h₂ h₁)

private lemma pow_mono {d e : ℕ} (h : d ≤ e) : (10:ℤ)^d ≤ 10^e :=
  pow_le_pow_right₀ (by norm_num) h

-- The shifted bounds can differ only at these offsets from a square or a pronic number.
private lemma residues (s : ZMod 100) :
    (s^2+1 ≠ 0 ∧ s^2+2 ≠ 0) ∧
    (s^2-s+1 ≠ 0 ∧ s^2-s+2 ≠ 0 ∧ s^2-s+3 ≠ 0 ∧
     s^2-s+4 ≠ 0 ∧ s^2-s+5 ≠ 0 ∧ s^2-s+6 ≠ 0) := by
  revert s
  decide

private lemma shifted {s : ℤ} (hs : 4 ≤ s) (d : ℕ) :
    atScale ((s+1)^3) (s+3) ((10:ℤ)^d) ↔ atScale (s^3) s ((10:ℤ)^d) := by
  let t : ℤ := 10^d
  change atScale ((s+1)^3) (s+3) t ↔ atScale (s^3) s t
  rw [scale_self (by omega)]
  have hu : (s+1)^3 = (s+3)*(s^2+3)-8 := by ring
  have hl : (s+1)^3 = (s+4)*(s^2-s+7)-27 := by ring
  have hp : 0 ≤ s+3 := by omega
  have hq : 0 ≤ s+4 := by omega
  have upper : (s+3)*t ≤ (s+1)^3 → t ≤ s^2+2 := by
    intro h
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show s^2+3 ≤ t by omega) hp
    omega
  have lower : (s+1)^3 < (s+4)*t → s^2-s < t := by
    intro h
    by_contra! hn
    have := mul_le_mul_of_nonneg_left hn hq
    nlinarith
  have upper' : t ≤ s^2 → (s+3)*t ≤ (s+1)^3 := by
    intro h
    have := mul_le_mul_of_nonneg_left h hp
    nlinarith
  have lower' : s^2-s+7 ≤ t → (s+1)^3 < (s+4)*t := by
    intro h
    have := mul_le_mul_of_nonneg_left h hq
    omega
  have avoid (ht : s^2-s < t) :
      (t ≤ s^2+2 → t ≤ s^2) ∧ s^2-s+7 ≤ t := by
    have hs' := mul_nonneg (show 0 ≤ s-4 by omega) (show 0 ≤ s+3 by omega)
    have hd : 2 ≤ d := by
      by_contra! hn
      have := pow_mono (show d ≤ 1 by omega)
      change t ≤ 10^1 at this
      norm_num at this
      nlinarith
    obtain ⟨e, he⟩ : ∃ e, d = e+2 := ⟨d-2, by omega⟩
    have hz : (t : ZMod 100) = 0 := by
      change (↑((10:ℤ)^d) : ZMod 100) = 0
      push_cast
      rw [he, pow_add, show (10:ZMod 100)^2 = 0 by decide, mul_zero]
    have R := residues (s : ZMod 100)
    have transfer (q : ℤ) (h : t = q) : (q : ZMod 100) = 0 := h ▸ hz
    obtain ⟨⟨a,b⟩,c,f,g,i,j,k⟩ := R
    constructor
    · intro h
      by_contra! hn
      have E : t = s^2+1 ∨ t = s^2+2 := by omega
      rcases E with E|E
      · exact a (by simpa using transfer _ E)
      · exact b (by simpa using transfer _ E)
    · by_contra! hn
      have E : t = s^2-s+1 ∨ t = s^2-s+2 ∨ t = s^2-s+3 ∨
          t = s^2-s+4 ∨ t = s^2-s+5 ∨ t = s^2-s+6 := by omega
      rcases E with E|E|E|E|E|E
      · exact c (by simpa using transfer _ E)
      · exact f (by simpa using transfer _ E)
      · exact g (by simpa using transfer _ E)
      · exact i (by simpa using transfer _ E)
      · exact j (by simpa using transfer _ E)
      · exact k (by simpa using transfer _ E)
  constructor
  · rintro ⟨h₁,h₂⟩
    have h := lower (by convert h₂ using 2; ring)
    exact ⟨h,(avoid h).1 (upper h₁)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨upper' h₂, by convert lower' (avoid h₁).2 using 2; ring⟩

private lemma small (k : ℕ) (hk : k ≤ 4) :
    starts (k^3) (k+2) ↔ k=4 := by
  constructor
  · rintro ⟨_,d,h⟩
    by_cases hd : d = 0
    · subst d
      interval_cases k <;> norm_num [atScale] at h
    · have hl := pow_mono (show 1 ≤ d by omega)
      norm_num at hl
      interval_cases k <;> norm_num [atScale] at h <;> omega
  · rintro rfl
    exact ⟨Or.inl (by decide),1,by norm_num [atScale]⟩

private lemma small_self (s : ℕ) (hs : 1 < s) (hs' : s ≤ 3) :
    ¬starts (s^3) s := by
  rintro ⟨_,d,h⟩
  by_cases hd : d = 0
  · subst d
    interval_cases s <;> norm_num [atScale] at h
  · have hl := pow_mono (show 1 ≤ d by omega)
    norm_num at hl
    interval_cases s <;> norm_num [atScale] at h <;> omega

private lemma first : ∀ k : ℕ, starts (k^3) (k+2) ↔ k=4 ∨
    ∃ s : ℕ, 1 < s ∧ k=s+1 ∧ starts (s^3) s := by
  intro k
  by_cases hk : k ≤ 4
  · rw [small k hk]
    exact ⟨Or.inl, fun H => H.elim id (by
      rintro ⟨s,hs,rfl,h⟩
      exact (small_self s hs (by omega) h).elim)⟩
  · obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
    have hs : (4:ℤ) ≤ s := by exact_mod_cast (show 4 ≤ s by omega)
    have H : starts ((s+1)^3) (s+1+2) ↔ starts (s^3) s := by
      simp only [starts, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have e : (s:ℤ)+1+2 = s+3 := by ring
      rw [e, or_iff_left_of_imp (fun _ => by omega), or_iff_left_of_imp (fun _ => by omega)]
      simp only [show 0 < s+1+2 by omega, show 0 < s by omega, true_and]
      exact exists_congr (shifted hs)
    rw [H]
    exact ⟨fun h => Or.inr ⟨s,by omega,rfl,h⟩, fun h => h.elim
      (fun e => by omega) (by rintro ⟨a,_,ha,hh⟩; rwa [show a = s by omega] at hh)⟩

private lemma powers (j : ℕ) : starts ((10^j)^3) (10^j) := by
  refine ⟨Or.inl (by positivity), 2*j, ?_⟩
  push_cast
  rw [scale_self (by positivity), ← pow_mul, mul_comm 2 j]
  constructor
  · have : (0:ℤ) < 10^j := by positivity
    linarith
  · rfl

private lemma range (s m d : ℕ) (hm : 0 < m) (ha : 8*m^3 ≤ s+3*m)
    (hb : (2*m+1)^3 ≤ s+3*m+1) :
    atScale (((s:ℤ)+m)^3) (s+3*(m:ℤ)) (10^d) ↔
      (s:ℤ)^2-s+3*(m:ℤ)^2+3*m+1 ≤ 10^d ∧ (10:ℤ)^d < s^2+3*(m:ℤ)^2 := by
  let a : ℤ := s+3*(m:ℤ)
  let b : ℤ := (s:ℤ)^2+3*(m:ℤ)^2
  let c : ℤ := (s:ℤ)^2-s+3*(m:ℤ)^2+3*m+1
  let t : ℤ := 10^d
  have h₁ : ((s:ℤ)+m)^3 = a*b-8*(m:ℤ)^3 := by dsimp [a,b]; ring
  have h₂ : ((s:ℤ)+m)^3 = (a+1)*c-(2*(m:ℤ)+1)^3 := by dsimp [a,c]; ring
  have ha' : 8*(m:ℤ)^3 ≤ a := by dsimp [a]; exact_mod_cast ha
  have hb' : (2*(m:ℤ)+1)^3 ≤ a+1 := by dsimp [a]; exact_mod_cast hb
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hpa : 0 < 8*(m:ℤ)^3 := by positivity
  have hpb : 0 < (2*(m:ℤ)+1)^3 := by positivity
  have hp : 0 ≤ a := by omega
  have hp' : 0 ≤ a+1 := by omega
  change (a*t ≤ ((s:ℤ)+m)^3 ∧ ((s:ℤ)+m)^3 < (a+1)*t) ↔ c ≤ t ∧ t < b
  rw [and_comm]
  apply and_congr
  · rw [h₂]
    constructor
    · intro h
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show t ≤ c-1 by omega) hp'
      linarith
    · intro h
      have := mul_le_mul_of_nonneg_left h hp'
      omega
  · rw [h₁]
    constructor
    · intro h
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn hp
      omega
    · intro h
      have := mul_le_mul_of_nonneg_left (show t ≤ b-1 by omega) hp
      linarith

private lemma division {k c t : ℤ} (h : 0 < k+c) :
    t ≤ bound k c ↔ (k+c)*t ≤ k^3 := by
  unfold bound
  rw [← sub_le_iff_le_add', Int.le_ediv_iff_mul_le h]
  have e := cube_div k c
  constructor <;> intro hh <;> nlinarith

private lemma general (k m d : ℕ) (hk : 0 < k) :
    atScale ((k:ℤ)^3) (k+2*(m:ℤ)) (10^d) ↔
    bound k (2*m+1) < 10^d ∧ (10:ℤ)^d ≤ bound k (2*m) := by
  have hp : (0:ℤ) < k := by exact_mod_cast hk
  have h₁ := division (k := k) (c := 2*(m:ℤ)) (t := (10:ℤ)^d) (by positivity)
  have h₂ := not_congr (division (k := k) (c := 2*(m:ℤ)+1) (t := (10:ℤ)^d) (by positivity))
  push Not at h₂
  rw [← add_assoc] at h₂
  unfold atScale
  rw [← h₁, ← h₂, and_comm]

private lemma odd (r : ℕ) : let x := oddRoot r; let m := ⌈x⌉₊
    (starts (m^3) m ↔ 5 ≤ firstDecimal x) ∧
    (starts (m^3) m ↔ (m:ℝ)-1/2 < x) := by
  let x := oddRoot r
  let m := ⌈x⌉₊
  let n : ℤ := 10^(2*r+1)
  change (starts (m^3) m ↔ 5 ≤ firstDecimal x) ∧
    (starts (m^3) m ↔ (m:ℝ)-1/2 < x)
  have hn : (n:ℝ) = x^2 := by
    change (↑((10:ℤ)^(2*r+1)) : ℝ) = (Real.sqrt 10 * ((10^r:ℕ):ℝ))^2
    push_cast
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm r 2, pow_succ']
  have hirr : Irrational x := by
    have hi : Irrational (Real.sqrt 10) := by norm_num
    have h := hi.mul_ratCast (q := (10:ℚ)^r) (by positivity)
    simpa [x, oddRoot] using h
  have hx : 3 < x := by
    have h₁ : 3 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h₂ : (1:ℝ) ≤ (10:ℝ)^r := one_le_pow₀ (by norm_num)
    simp only [x, oddRoot, Nat.cast_pow, Nat.cast_ofNat]
    exact h₁.trans_le (le_mul_of_one_le_right (Real.sqrt_nonneg _) h₂)
  have hxm : x < (m:ℝ) :=
    (Nat.le_ceil x).lt_of_ne (hirr.ne_nat m)
  have hmx : (m:ℝ)-1 < x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    dsimp [m]
    linarith
  have hm : 0 < m := by
    have : (0:ℝ) < m := by linarith
    exact_mod_cast this
  have hmR : (3:ℝ) < m := hx.trans hxm
  have hmZ : (0:ℤ) < m := by exact_mod_cast hm
  have hnZ : n ≤ (m:ℤ)^2 := by
    have H := (sq_lt_sq₀ (show 0 ≤ x by linarith) (show (0:ℝ) ≤ m by positivity)).2 hxm
    rw [← hn] at H
    exact_mod_cast H.le
  -- Both scale bounds confine the power of ten to the decade around x².
  have Hscale : starts (m^3) m ↔ (m:ℤ)^2-m < n := by
    simp only [starts, Nat.cast_pow]
    constructor
    · rintro ⟨_,d,h⟩
      obtain ⟨hlo,hhi⟩ := (scale_self hmZ).1 h
      have hloR : (m:ℝ)^2-m < (10:ℝ)^d := by exact_mod_cast hlo
      have hhiR : (10:ℝ)^d ≤ (m:ℝ)^2 := by exact_mod_cast hhi
      have H₁ : (10:ℝ)^d < 10*x^2 := by
        have A : (m:ℝ) < 2*x := by linarith
        have B := (sq_lt_sq₀ (show (0:ℝ) ≤ m by positivity) (show 0 ≤ 2*x by linarith)).2 A
        nlinarith
      have H₂ : x^2 < 10*(10:ℝ)^d := by
        have B := (sq_lt_sq₀ (show 0 ≤ x by linarith) (show (0:ℝ) ≤ m by positivity)).2 hxm
        have C := mul_pos (show (0:ℝ) < m by positivity) (show (m:ℝ)-2 > 0 by linarith)
        nlinarith
      have hnd : (n:ℝ) = (10:ℝ)^(2*r+1) := by simp [n]
      rw [← hn, hnd, ← pow_succ'] at H₁ H₂
      have A := (pow_lt_pow_iff_right₀ (show (1:ℝ) < 10 by norm_num)).1 H₁
      have B := (pow_lt_pow_iff_right₀ (show (1:ℝ) < 10 by norm_num)).1 H₂
      obtain rfl : d = 2*r+1 := by omega
      exact hlo
    · intro h
      exact ⟨Or.inl hm, 2*r+1, (scale_self hmZ).2 ⟨h,hnZ⟩⟩
  -- The squared half-integer threshold lies strictly between consecutive integers.
  have Hhalf : (m:ℤ)^2-m < n ↔ (m:ℝ)-1/2 < x := by
    rw [← sq_lt_sq₀ (show (0:ℝ) ≤ (m:ℝ)-1/2 by linarith) (show 0 ≤ x by linarith), ← hn]
    constructor
    · intro h
      have A : (m:ℤ)^2-m+1 ≤ n := by omega
      have B : (m:ℝ)^2-m+1 ≤ (n:ℝ) := by exact_mod_cast A
      nlinarith
    · intro h
      have B : (m:ℝ)^2-m < (n:ℝ) := by nlinarith
      exact_mod_cast B
  have Hfloor : ⌊x⌋ = (m:ℤ)-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨hmx.le, by linarith⟩
  have Hdecimal : 5 ≤ firstDecimal x ↔ (m:ℝ)-1/2 < x := by
    unfold firstDecimal
    rw [Int.le_floor, Int.fract, Hfloor]
    push_cast
    have Hne : (m:ℝ)-1/2 ≠ x := by
      have H := hirr.ne_rat ((m:ℚ)-1/2)
      push_cast at H
      exact Ne.symm H
    constructor
    · intro h
      exact (show (m:ℝ)-1/2 ≤ x by linarith).lt_of_ne Hne
    · intro h
      linarith
  exact ⟨Hscale.trans (Hhalf.trans Hdecimal.symm), Hscale.trans Hhalf⟩

end OMA.S_oeis_a052210

open OMA.S_oeis_a052210 in
theorem OMA.solution : type_of% @OMA.S_oeis_a052210.main :=
  ⟨first, powers, odd, range, general⟩
