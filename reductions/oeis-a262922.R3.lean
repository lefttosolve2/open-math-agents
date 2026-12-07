import OMAStatements.S_oeis_a262922

/-!
# Finite arithmetic tests for affine cycles of the A262922 recurrence

For each proposed stride T, both hypotheses below are finite search problems.
Every compatible offset satisfies R ≤ 7*T+7. At index `j + k*T` the candidate value is `C j + k*s j`.
The entry at phase T is the entry at phase zero in the next block.
Both the slope and the signed intercept have explicit bounds independent of
the initial value and of when quasi-periodicity begins.

An ordinary step has constant gcd. The gcd of the two affine expressions
divides their determinant, so testing all residues modulo its absolute
value checks constancy. At a zero determinant the two expressions are
proportional. Division then returns the reduced numerator of their slope
ratio. The two steps below separate cycles with and without this branch.

The estimate on R uses the periodic quantity
`s j * (j+2+R) - T * C j - 7 * s j`. It decreases weakly on additions.
At an ordinary division by g, multiplying its next value by g gives the
present value plus the present slope. A proportional division takes it to
a nonpositive value. Its maximum is therefore at most `6*T`.

The growth and affine-progression lemmas are from Air-crypto's merged R1.
The affine gcd classification and its extension to integer indices use
Takagi-Masao's proposed R2 (upstream PR 208011).
-/

namespace OMA.A262922Finite

/-- An unbounded affine divisor of an affine expression forces the two
expressions to be proportional. -/
theorem affine_dvd_implies_proportional {a b c d N : ℕ} (hb : 0 < b)
    (h : ∀ k ≥ N, a + k * b ∣ c + k * d) : b * c = d * a := by
  let determinant := (b : ℤ) * c - (d : ℤ) * a
  let k := N + determinant.natAbs + 1
  have hk : N ≤ k := by dsimp [k]; omega
  have hcast : ((a : ℤ) + k * b) ∣ (c : ℤ) + k * d := by
    exact_mod_cast h k hk
  have hleft : ((a : ℤ) + k * b) ∣ determinant := by
    have h₁ := dvd_mul_of_dvd_right hcast (b : ℤ)
    have h₂ := dvd_mul_right ((a : ℤ) + k * b) (d : ℤ)
    have hdet : (b : ℤ) * ((c : ℤ) + k * d) - ((a : ℤ) + k * b) * d = determinant := by
      unfold determinant
      ring
    rw [← hdet]
    exact h₁.sub h₂
  have hnat : a + k * b ∣ determinant.natAbs := by
    have hdvd := Int.natAbs_dvd_natAbs.mpr hleft
    rw [show (a : ℤ) + k * b = ((a + k * b : ℕ) : ℤ) by push_cast; rfl] at hdvd
    simpa only [Int.natAbs_natCast] using hdvd
  by_contra hne
  have hd : determinant ≠ 0 := by
    intro hz
    exact hne (by exact_mod_cast sub_eq_zero.mp hz)
  have hlarge : determinant.natAbs < a + k * b := by
    have hmul := Nat.le_mul_of_pos_right k hb
    dsimp [k] at *
    omega
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)


/-- Two adjacent affine lanes either have a fixed gcd everywhere or the
input is proportional to the target time and the output is constant. -/
theorem affine_lane_gcd_or_reset {a b c d n T R : ℕ}
    (hc : 0 < c) (hn : 0 < n)
    (hstep : ∀ k : ℕ, c + k * d =
      if (a + k * b).gcd (n + k * T) = 1
      then (a + k * b) + (n + k * T) + R
      else (a + k * b) / (a + k * b).gcd (n + k * T)) :
    (∃ g, ∀ k, (a + k * b).gcd (n + k * T) = g) ∨
    (0 < b ∧ d = 0 ∧ T * a = b * n) := by
  let g (k : ℕ) := (a + k * b).gcd (n + k * T)
  have gpos (k : ℕ) : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
  have divide (k : ℕ) (hk : g k ≠ 1) : a + k * b = (c + k * d) * g k := by
    have he := hstep k
    change c + k * d = if g k = 1 then _ else _ at he
    rw [if_neg hk] at he
    rw [he, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  by_cases hadd : d = b + T ∧ c = a + n + R
  · left
    refine ⟨1, fun k => ?_⟩
    by_contra hk
    have hg := gpos k
    have hmul := divide k hk
    have hle := Nat.le_mul_of_pos_right (c + k * d) hg
    obtain ⟨hd, hca⟩ := hadd
    nlinarith
  have add_unique (i j : ℕ) (hi : g i = 1) (hj : g j = 1) : i = j := by
    have add_eq (k : ℕ) (hk : g k = 1) :
        c + k * d = (a + k * b) + (n + k * T) + R := by
      have he := hstep k
      change c + k * d = if g k = 1 then _ else _ at he
      rwa [if_pos hk] at he
    have h₁ := add_eq i hi
    have h₂ := add_eq j hj
    have hmul : ((i : ℤ) - j) * ((d : ℤ) - b - T) = 0 := by
      zify at h₁ h₂
      linear_combination h₁ - h₂
    rcases mul_eq_zero.mp hmul with hz | hz
    · omega
    · have hd : d = b + T := by omega
      exact (hadd ⟨hd, by rw [hd] at h₁; nlinarith⟩).elim
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, g k ≠ 1 := by
    by_cases ha : ∃ i, g i = 1
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i + 1, fun k hk h => by have := add_unique i k hi h; omega⟩
    · exact ⟨0, fun k _ h => ha ⟨k, h⟩⟩
  by_cases hd : 0 < d
  · have hdet : d * a = b * c := affine_dvd_implies_proportional hd (N := N)
      (fun k hk => ⟨g k, divide k (hN k hk)⟩)
    have hgN := gpos N
    have hNne := hN N le_rfl
    have hNmul := divide N hNne
    have hcancel : (c + N * d) * (d * g N) = (c + N * d) * b := by
      linear_combination d * hNmul.symm + hdet
    have hfactor : d * g N = b := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    have hbase : a = c * g N := by
      rw [← hfactor] at hNmul
      nlinarith only [hNmul]
    left
    refine ⟨g N, fun k => ?_⟩
    have hx : a + k * b = (c + k * d) * g N := by rw [hbase, ← hfactor]; ring
    have hk : g k ≠ 1 := by
      intro hg
      have hr := hstep k
      change c + k * d = if g k = 1 then _ else _ at hr
      rw [if_pos hg] at hr
      have hle := Nat.le_mul_of_pos_right (c + k * d) hgN
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) ((divide k hk).symm.trans hx)
  · have hd0 : d = 0 := by omega
    by_cases hb : 0 < b
    · right
      refine ⟨hb, hd0, ?_⟩
      have hdiv (k : ℕ) (hk : N ≤ k) : a + k * b ∣ c * n + k * (c * T) := by
        have he := divide k (hN k hk)
        simp only [hd0, mul_zero, add_zero] at he
        rw [he, show c * n + k * (c * T) = c * (n + k * T) by ring]
        exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right _ _)
      have hz := affine_dvd_implies_proportional hb hdiv
      have hcancel : c * (T * a) = c * (b * n) := by linear_combination -hz
      exact Nat.eq_of_mul_eq_mul_left hc hcancel
    · have hb0 : b = 0 := by omega
      left
      refine ⟨g N, fun k => ?_⟩
      have hx : a = c * g N := by
        simpa [hb0, hd0] using divide N (hN N le_rfl)
      have hk : g k ≠ 1 := by
        intro hg
        have hr := hstep k
        change c + k * d = if g k = 1 then _ else _ at hr
        rw [if_pos hg, hb0, hd0] at hr
        have hle := Nat.le_mul_of_pos_right c (gpos N)
        omega
      have hh : a = c * g k := by simpa [hb0, hd0] using divide k hk
      exact Nat.eq_of_mul_eq_mul_left hc (hh.symm.trans hx)

/-- A fixed gcd on an integer arithmetic progression also holds at the
extrapolated points. -/
theorem fixed_gcd_int {a b n T g : ℕ}
    (hg : 0 < g) (h : ∀ k : ℕ, (a + k * b).gcd (n + k * T) = g) (k : ℤ) :
    ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T) = g := by
  have fixed (j : ℕ) :
      (g : ℤ) ∣ (a : ℤ) + j * b ∧ (g : ℤ) ∣ (n : ℤ) + j * T := by
    exact ⟨by exact_mod_cast (h j ▸ Nat.gcd_dvd_left (a + j * b) (n + j * T)),
      by exact_mod_cast (h j ▸ Nat.gcd_dvd_right (a + j * b) (n + j * T))⟩
  have h0 := fixed 0
  have h1 := fixed 1
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  simp only [Nat.cast_one, one_mul] at h1
  have hb : (g : ℤ) ∣ (b : ℤ) := by
    simpa using h1.1.sub h0.1
  have hT : (g : ℤ) ∣ (T : ℤ) := by
    simpa using h1.2.sub h0.2
  let d := ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T)
  change d = g
  apply Nat.dvd_antisymm _ (Int.dvd_gcd
    (h0.1.add (dvd_mul_of_dvd_right hb k)) (h0.2.add (dvd_mul_of_dvd_right hT k)))
  have lift (c : ℕ) (hc : 0 < c) (hA : (c : ℤ) ∣ (a : ℤ) + k * b)
      (hB : (c : ℤ) ∣ (n : ℤ) + k * T) : c ∣ g := by
    let j := (k + (c : ℤ) * (k.natAbs + 1)).toNat
    have hcast : (j : ℤ) = k + (c : ℤ) * (k.natAbs + 1) := by
      apply Int.toNat_of_nonneg
      have hkg : -(k.natAbs : ℤ) ≤ k := by rcases Int.natAbs_eq k with h' | h' <;> omega
      have hle := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ c by omega)
        (show (0 : ℤ) ≤ k.natAbs + 1 by positivity)
      linarith
    rw [← h j]
    apply Nat.dvd_gcd
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (a : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * b =
        ((a : ℤ) + k * b) + (c : ℤ) * ((k.natAbs + 1) * b) by ring]
      exact hA.add (dvd_mul_right _ _)
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (n : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * T =
        ((n : ℤ) + k * T) + (c : ℤ) * ((k.natAbs + 1) * T) by ring]
      exact hB.add (dvd_mul_right _ _)
  have hA : (d : ℤ) ∣ (a : ℤ) + k * b := Int.gcd_dvd_left _ _
  have hB : (d : ℤ) ∣ (n : ℤ) + k * T := Int.gcd_dvd_right _ _
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_dvd_iff] at hA hB
    have hh := lift (g + 1) (by omega)
      (by rw [hA]; exact dvd_zero _) (by rw [hB]; exact dvd_zero _)
    have := Nat.le_of_dvd hg hh
    omega
  · exact lift d (Nat.pos_of_ne_zero hd) hA hB

theorem signed_affine_edge {a b c d m T K R : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) (hT : 0 < T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let A := (a : ℤ) - (K : ℤ)*b
    let C := (c : ℤ) - (K : ℤ)*d
    (A*T = (b : ℤ)*m ∧ d = 0 ∧ 0 < C ∧ C*(b.gcd T : ℤ) = b ∧ C ≤ b) ∨
    (A*T ≠ (b : ℤ)*m ∧ ∃ g : ℕ, 0 < g ∧
      (∀ i : ℤ, (A+i*b).gcd ((m : ℤ)+i*T) = g) ∧
      ((g = 1 ∧ d = b+T ∧ C = A+m+R) ∨
       (2 ≤ g ∧ d*g = b ∧ C*g = A))) := by
  dsimp only
  have det : ((a : ℤ) - (K : ℤ)*b)*T = (b : ℤ)*m ↔
      T*a = b*(K*T+m) := by
    constructor
    · intro he
      exact_mod_cast (show (T : ℤ)*a = (b : ℤ)*(K*T+m) by linear_combination he)
    · intro he
      zify at he
      linear_combination he
  have scaled (he : T*a = b*(K*T+m)) (k : ℕ) :
      T * (a+k*b).gcd (K*T+m+k*T) = b.gcd T * (K*T+m+k*T) := by
    have hx : T*(a+k*b) = b*(K*T+m+k*T) := by linear_combination he
    rw [← Nat.gcd_mul_left, hx, Nat.gcd_mul_right]
  rcases affine_lane_gcd_or_reset hc (by omega : 0 < K*T+m) h with ⟨g,hg⟩ | ⟨hb,hd,he⟩
  · right
    have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨?_, g, hpos, ?_, ?_⟩
    · intro hprop
      have s0 := scaled (det.mp hprop) 0
      have s1 := scaled (det.mp hprop) 1
      rw [hg 0] at s0
      rw [hg 1] at s1
      have hcop := Nat.gcd_pos_of_pos_right b hT
      have hgap := Nat.mul_pos hcop hT
      simp only [zero_mul, add_zero, one_mul, Nat.mul_add] at s0 s1
      omega
    · intro i
      have hi := fixed_gcd_int hpos hg (i-(K : ℤ))
      push_cast at hi
      convert hi using 2 <;> ring
    · by_cases hg1 : g = 1
      · have h0 := h 0
        have h1 := h 1
        rw [if_pos ((hg 0).trans hg1)] at h0
        rw [if_pos ((hg 1).trans hg1)] at h1
        simp at h0 h1
        have he : d = b + T := by omega
        refine Or.inl ⟨hg1, he, ?_⟩
        rw [he]
        push_cast
        have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
        linarith
      · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
          have he := h k
          rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
          have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
          rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
        have h0 : c * g = a := by simpa using mul 0
        have h1 : (c + d) * g = a + b := by simpa using mul 1
        have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
        refine Or.inr ⟨by omega, he, ?_⟩
        rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · left
    subst d
    let k := c+1
    let n := K*T+m+k*T
    let x := a+k*b
    let g := x.gcd n
    have hn : 0 < n := by dsimp [n]; omega
    have hk : c < x := by
      have hkb := Nat.le_mul_of_pos_right k hb
      dsimp [k,x] at *
      omega
    have hstep := h k
    change c+k*0 = (if g=1 then x+n+R else x/g) at hstep
    simp only [mul_zero, add_zero] at hstep
    have hg : g ≠ 1 := by intro hg; rw [if_pos hg] at hstep; omega
    rw [if_neg hg] at hstep
    have hx : c*g = x := by rw [hstep, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    have hxT : T*x = b*n := by dsimp [x,n]; linear_combination he
    have hs : T*g = b.gcd T * n := scaled he k
    have hcn : (c*(b.gcd T))*n = b*n := by
      calc _ = c*(T*g) := by rw [hs, Nat.mul_assoc]
           _ = T*(c*g) := by ring
           _ = _ := by rw [hx,hxT]
    have hcb : c*(b.gcd T) = b := Nat.eq_of_mul_eq_mul_right hn hcn
    have hle : c ≤ b := (Nat.le_mul_of_pos_right c (Nat.gcd_pos_of_pos_right b hT)).trans_eq hcb
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨det.mpr he, trivial, by exact_mod_cast hc, by exact_mod_cast hcb, by exact_mod_cast hle⟩

end OMA.A262922Finite

namespace OMA.A262922Finite
theorem offset_div_strict {Z W L : ℤ} {g : ℕ} (hL : 0 ≤ L) (hg : 2 ≤ g)
    (he : (g:ℤ)*Z ≤ W+L) : Z < W ∨ Z ≤ L := by
  by_contra! hn
  have hz : 0 ≤ Z := by omega
  have h := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ g by exact_mod_cast hg) hz
  omega

theorem cyclic_cap {Z : ℕ → ℤ} {T : ℕ} {L : ℤ}
    (hc : Z T = Z 0) (step : ∀ i < T, Z (i+1) ≤ Z i ∨ Z (i+1) ≤ L)
    (sp : ∃ i < T, Z (i+1) < Z i ∨ Z (i+1) ≤ L) (j : ℕ) (hj : j ≤ T) :
    Z j ≤ L := by
  have walk (i d : ℕ) (hid : i+d ≤ T) : Z (i+d) ≤ Z i ∨ Z (i+d) ≤ L := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      change Z (i+d+1) ≤ Z i ∨ Z (i+d+1) ≤ L
      rcases step (i+d) (by omega) with h | h
      · rcases h1 with h1 | h1
        · exact Or.inl (h.trans h1)
        · exact Or.inr (h.trans h1)
      · exact Or.inr h
  obtain ⟨k,hk,hstep⟩ := sp
  have front := walk 0 k (by omega)
  have current := walk 0 j (by omega)
  simp only [Nat.zero_add] at front current
  have hend := walk (k+1) (T-(k+1)) (by omega)
  rw [show k+1+(T-(k+1)) = T by omega, hc] at hend
  omega

end OMA.A262922Finite


namespace OMA.A262922Finite

theorem ordinary_offset_bound {T R : ℕ} {s : ℕ → ℕ} {C : ℕ → ℤ}
    (hT : 0 < T) (hclose : s T = s 0)
    (hedge : ∀ j < T, ∃ g : ℕ, 0 < g ∧
      (∀ i : ℤ, (C j + i * s j).gcd ((j : ℤ) + 2 + i * T) = g) ∧
      ((g = 1 ∧ s (j+1) = s j + T) ∨ (2 ≤ g ∧ s (j+1) * g = s j)))
    (hW : ∀ j < T, (s j : ℤ) * ((j : ℤ) + 2 + R) - (T : ℤ) * C j ≤
      7*(s j:ℤ)+6*(T:ℤ)) : R ≤ 7*T+7 := by
  have hst : 0 < s 0 := by
    let j := T-1
    have hj : j+1 = T := by dsimp [j]; omega
    obtain ⟨g, _, hg, he⟩ := hedge j (by omega)
    have hg' := hg (-1)
    rw [show (j : ℤ)+2+(-1)*(T:ℤ) = 1 by omega] at hg'
    simp only [Int.gcd_one_right] at hg'
    rcases he with ⟨_,hs⟩ | ⟨hge,_⟩
    · rw [hj,hclose] at hs
      omega
    · omega
  have hpos (j : ℕ) (hj : j ≤ T) : 0 < s j := by
    induction j with
    | zero => exact hst
    | succ j ih =>
      have hp := ih (by omega)
      obtain ⟨g, _, _, he⟩ := hedge j (by omega)
      rcases he with ⟨_,he⟩ | ⟨_,he⟩
      · omega
      · by_contra hz
        have hx : s (j+1) = 0 := by omega
        rw [hx,zero_mul] at he
        omega
  obtain ⟨j, h, hj, hh⟩ : ∃ j : ℕ, ∃ h : ℤ, j < T ∧ (j:ℤ)+2 = h*T := by
    by_cases ht : T=1
    · exact ⟨0, 2, by omega, by omega⟩
    · exact ⟨T-2, 1, by omega, by omega⟩
  obtain ⟨g, _, hg, hedgej⟩ := hedge j hj
  have hneg := hg (-h)
  rw [hh, show h*(T:ℤ) + -h*T = 0 by ring, Int.gcd_zero_right] at hneg
  have hgs : g ≤ s j := by
    rcases hedgej with ⟨hg1,_⟩ | ⟨_,hs⟩
    · have := hpos j (by omega)
      omega
    · rw [← hs]
      simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_right g (hpos (j+1) (by omega))
  have hb : C j + -h*s j ≤ (s j : ℤ) := by
    have hle : C j + -h*s j ≤ ((C j + -h*s j).natAbs : ℤ) := Int.le_natAbs
    rw [hneg] at hle
    omega
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (T:ℤ) by omega)
  have hsmall := hW j hj
  rw [hh] at hsmall
  have hspos : (1:ℤ) ≤ s j := by have := hpos j (by omega); omega
  have hTb := mul_le_mul_of_nonneg_left hspos (show (0:ℤ) ≤ T by omega)
  by_contra hlarge
  have hge : (7:ℤ)*T+8 ≤ R := by omega
  have hgt := mul_le_mul_of_nonneg_left hge (show 0 ≤ (s j:ℤ) by omega)
  nlinarith only [hmul, hsmall, hTb, hgt, hspos]

end OMA.A262922Finite

namespace OMA.A262922Finite

theorem intercept_bound {T R : ℕ} {C : ℕ → ℤ} {D : ℕ}
    (hD : D ≤ 6*T) (hclose : C T = C 0 + D)
    (hstep : ∀ j < T, C (j+1) = C j + ((j+2+R : ℕ) : ℤ) ∨
      (∃ g : ℕ, 2 ≤ g ∧ C (j+1) * (g : ℤ) = C j) ∨ (C (j+1)).natAbs ≤ 6*T)
    (hspecial : ∃ j < T, (∃ g : ℕ, 2 ≤ g ∧ C (j+1) * (g : ℤ) = C j) ∨
      (C (j+1)).natAbs ≤ 6*T)
    (j : ℕ) (hj : j ≤ T) :
    (C j).natAbs ≤ 3*T*(T+R+2+6*T) + 18*T := by
  let L := T+R+2+6*T
  have hL : 6*T ≤ L := by dsimp [L]; omega
  have halve {i g : ℕ} (hg : 2 ≤ g) (he : C (i+1) * (g : ℤ) = C i) :
      2 * (C (i+1)).natAbs ≤ (C i).natAbs := by
    have e := congrArg Int.natAbs he
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at e
    have hl := Nat.mul_le_mul_left (C (i+1)).natAbs hg
    simpa [Nat.mul_comm 2, e] using hl
  have step (i : ℕ) (hi : i < T) : (C (i+1)).natAbs ≤ (C i).natAbs + L := by
    rcases hstep i hi with hadd | ⟨g, hg, he⟩ | hreset
    · have h := Int.natAbs_add_le (C i) ((i+2+R : ℕ) : ℤ)
      rw [hadd]
      simp only [Int.natAbs_natCast] at h
      dsimp [L]
      omega
    · have h := halve hg he
      omega
    · omega
  have walk (i d : ℕ) (hid : i+d ≤ T) :
      (C (i+d)).natAbs ≤ (C i).natAbs + d * L := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := step (i+d) (by omega)
      calc
        (C (i+d.succ)).natAbs ≤ (C (i+d)).natAbs + L := h2
        _ ≤ ((C i).natAbs + d*L) + L := Nat.add_le_add_right h1 L
        _ = (C i).natAbs + d.succ*L := by rw [Nat.succ_mul, Nat.add_assoc]
  obtain ⟨k, hk, hkstep⟩ := hspecial
  have hcontract : 2 * (C (k+1)).natAbs ≤ (C k).natAbs + 2*L := by
    rcases hkstep with ⟨g,hg,he⟩ | hb
    · have h := halve hg he
      omega
    · omega
  have hfront := walk 0 k (by omega)
  simp only [Nat.zero_add] at hfront
  have htotal : k+1+(T-(k+1)) = T := by omega
  have hend := walk (k+1) (T-(k+1)) (by omega)
  rw [htotal] at hend
  have hsum := congrArg (fun i : ℕ => i * L) htotal
  simp only [Nat.add_mul, one_mul] at hsum
  have hanchor : (C 0).natAbs ≤ (C T).natAbs + D := by
    have h := Int.natAbs_add_le (C T) (-(D : ℤ))
    simpa only [hclose, add_neg_cancel_right, Int.natAbs_neg, Int.natAbs_natCast] using h
  have hstarted : (C 0).natAbs ≤ 2*(T*L)+12*T := by omega
  have hlast := walk 0 j (by omega)
  simp only [Nat.zero_add] at hlast
  have hmul := Nat.mul_le_mul_right L hj
  change (C j).natAbs ≤ 3*T*L + 18*T
  rw [Nat.mul_assoc]
  omega

end OMA.A262922Finite

namespace OMA.R_oeis_a262922_R3
open OMA.S_oeis_a262922

private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      interval_cases n <;> omega

private theorem linear_progression {a : ℕ → ℕ} {T N x : ℕ}
    (h : ∀ n ≥ N, a (n+2*T) + a n = 2*a (n+T)) (hx : N ≤ x) (k : ℕ) :
    (a (x+k*T) : ℤ) = a x + (k : ℤ)*((a (x+T) : ℤ)-a x) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hk1 =>
    have h2 := h (x+k*T) (by omega)
    have e1 : x+k*T+T = x+(k+1)*T := by ring
    have e2 : x+k*T+2*T = x+(k+2)*T := by ring
    rw [e1,e2] at h2
    have eqz : (a (x+(k+2)*T):ℤ) + a (x+k*T) = 2*a (x+(k+1)*T) := by exact_mod_cast h2
    push_cast at *
    linarith

private theorem affine_growth {R u T N x : ℕ} (h : ∀ n ≥ N,
    sequence R u (n+2*T) + sequence R u n = 2*sequence R u (n+T)) (hx : N ≤ x) :
    let d := sequence R u (x+T) - sequence R u x
    (∀ k, sequence R u (x+k*T) = sequence R u x+k*d) ∧ d ≤ 6*T := by
  let a := sequence R u
  have hz := linear_progression h hx
  have mono : a x ≤ a (x+T) := by
    by_contra! hn
    have hd : (a (x+T) : ℤ)-a x ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ (a x + 1 : ℤ) by positivity)
    have hz0 := hz (a x+1)
    change (a (x+(a x+1)*T):ℤ) = a x + ((a x+1:ℕ):ℤ)*((a (x+T):ℤ)-a x) at hz0
    push_cast at hz0
    have hp : (0:ℤ) ≤ a (x+(a x+1)*T) := by positivity
    linarith
  let d := a (x+T)-a x
  have steps (k : ℕ) : a (x+k*T) = a x+k*d := by
    have hh := hz k
    change (a (x+k*T):ℤ) = a x + (k:ℤ)*((a (x+T):ℤ)-a x) at hh
    rw [← Nat.cast_sub mono] at hh
    exact_mod_cast hh
  refine ⟨steps,?_⟩
  change d ≤ 6*T
  by_contra! hb
  let k := u+6*(x+R+6)+1
  have hge := Nat.mul_le_mul_left k (show 6*T+1 ≤ d by omega)
  have hg := growth R u (x+k*T)
  change a (x+k*T) ≤ _ at hg
  rw [steps k] at hg
  have hlarge : u+6*(x+R+6) < k := by dsimp [k]; omega
  nlinarith only [hg,hge,hlarge,Nat.zero_le (a x)]

private theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))


/-- Exclude closed tables in which every phase has a nonzero determinant. -/
def H1 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R ≤ 7*T+7 →
  ∀ (s : Fin (T+1) → ℕ) (C : Fin (T+1) → ℤ),
    (∀ j, s j ≤ 6*T ∧ (C j).natAbs ≤ 3*T*(T+R+2+6*T)+18*T ∧ (s j = 0 → 0 < C j)) →
    s (Fin.last T) = s 0 → C (Fin.last T) = C 0 + s 0 →
    (∀ j : Fin T,
      let m : ℤ := (j : ℕ) + 2
      let a := C j.castSucc
      let b : ℤ := s j.castSucc
      let δ := a*T - b*m
      let g := a.gcd m
      δ ≠ 0 ∧ (∀ k : Fin δ.natAbs, (a + (k.val : ℤ)*b).gcd (m + (k.val : ℤ)*T) = g) ∧
        (if g = 1 then s j.succ = s j.castSucc + T ∧ C j.succ = a + m + R
         else s j.succ * g = s j.castSucc ∧ C j.succ * g = a)) → False

/-- Exclude closed tables with a proportional division at some phase. -/
def H2 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R ≤ 7*T+7 →
  ∀ (s : Fin (T+1) → ℕ) (C : Fin (T+1) → ℤ),
    (∀ j, s j ≤ 6*T ∧ (C j).natAbs ≤ 3*T*(T+R+2+6*T)+18*T ∧ (s j = 0 → 0 < C j)) →
    s (Fin.last T) = s 0 → C (Fin.last T) = C 0 + s 0 →
    (∃ j : Fin T, C j.castSucc * T = (s j.castSucc : ℤ) * ((j : ℕ) + 2 : ℤ)) →
    (∀ j : Fin T,
      let m : ℤ := (j : ℕ) + 2
      let a := C j.castSucc
      let b : ℤ := s j.castSucc
      let δ := a*T - b*m
      let g := a.gcd m
      if δ = 0 then
        s j.succ = 0 ∧ 0 < C j.succ ∧ C j.succ * ((s j.castSucc).gcd T : ℤ) = b
      else (∀ k : Fin δ.natAbs, (a + (k.val : ℤ)*b).gcd (m + (k.val : ℤ)*T) = g) ∧
        (if g = 1 then s j.succ = s j.castSucc + T ∧ C j.succ = a + m + R
         else s j.succ * g = s j.castSucc ∧ C j.succ * g = a)) → False

/-- Every eventual affine tail supplies a bounded finite table, at its original stride. -/
theorem finite_table_of_period {R u T N : ℕ} (hu : 0 < u) (hT : 0 < T)
    (htail : ∀ n ≥ N, sequence R u (n+2*T)+sequence R u n = 2*sequence R u (n+T)) :
    R ≤ 7*T+7 ∧ ∃ (S : Fin (T+1) → ℕ) (B : Fin (T+1) → ℤ),
      (∀ j, S j ≤ 6*T ∧ (B j).natAbs ≤ 3*T*(T+R+2+6*T)+18*T ∧ (S j = 0 → 0 < B j)) ∧
      S (Fin.last T) = S 0 ∧ B (Fin.last T) = B 0 + S 0 ∧
      ∀ j : Fin T,
        let m : ℤ := (j : ℕ)+2
        let a := B j.castSucc
        let b : ℤ := S j.castSucc
        let δ := a*T-b*m
        let g := a.gcd m
        if δ = 0 then
          S j.succ = 0 ∧ 0 < B j.succ ∧ B j.succ*((S j.castSucc).gcd T : ℤ) = b
        else
          (∀ k : Fin δ.natAbs, (a+(k.val : ℤ)*b).gcd (m+(k.val : ℤ)*T) = g) ∧
          (if g = 1 then S j.succ = S j.castSucc+T ∧ B j.succ = a+m+R
           else S j.succ*g = S j.castSucc ∧ B j.succ*g = a) := by
  let K := N + 1
  let x (j : ℕ) := sequence R u (K*T+j)
  let s (j : ℕ) := x (j+T) - x j
  let C (j : ℕ) := (x j : ℤ) - (K : ℤ)*s j
  have hstart (j : ℕ) : N ≤ K*T+j := by
    have := Nat.le_mul_of_pos_right K hT
    dsimp [K] at *
    omega
  have hlane (j k : ℕ) : sequence R u (K*T+j+k*T) = x j + k*s j := by
    simpa [x, s, Nat.add_assoc] using (affine_growth htail (hstart j)).1 k
  have hs (j : ℕ) : s j ≤ 6*T := by
    simpa [s, x, Nat.add_assoc] using (affine_growth htail (hstart j)).2
  have xpos (j : ℕ) : 0 < x j := positive hu _ _
  have h1T := hlane 0 1
  have h2T := hlane 0 2
  have xT : x T = x 0 + s 0 := by simpa [x] using h1T
  have xTT : x (T+T) = x 0 + 2*s 0 := by simpa [x, two_mul, Nat.add_assoc] using h2T
  have sT : s T = s 0 := by change x (T+T) - x T = _; omega
  have cT : C T = C 0 + s 0 := by simp only [C, sT, xT, Nat.cast_add]; ring

  have edge (j : ℕ) :
      (C j*T = (s j : ℤ)*(j+2 : ℤ) ∧ s (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((s j).gcd T : ℤ) = s j ∧ C (j+1) ≤ s j) ∨
      (C j*T ≠ (s j : ℤ)*(j+2 : ℤ) ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*s j).gcd ((j+2 : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ s (j+1) = s j+T ∧ C (j+1) = C j+(j+2 : ℤ)+R) ∨
         (2 ≤ g ∧ s (j+1)*g = s j ∧ C (j+1)*g = C j))) := by
    have h (k : ℕ) :
        x (j+1)+k*s (j+1) =
          if (x j+k*s j).gcd (K*T+(j+2)+k*T) = 1 then
            x j+k*s j+(K*T+(j+2)+k*T)+R
          else (x j+k*s j)/(x j+k*s j).gcd (K*T+(j+2)+k*T) := by
      have recurrence :=  OMA.S_oeis_a262922.sequence.eq_2 R u (K*T+j+k*T)
      rw [show (K*T+j+k*T).succ = K*T+(j+1)+k*T by omega,
          show (K*T+j+k*T)+2 = K*T+(j+2)+k*T by omega,
          hlane (j+1) k, hlane j k] at recurrence
      exact recurrence
    simpa only [C, Nat.cast_add, Nat.cast_ofNat] using
      OMA.A262922Finite.signed_affine_edge (xpos j) (xpos (j+1)) (by omega : 0 < j+2) hT h

  have coarse (j : ℕ) :
      (s (j+1) = s j+T ∧ C (j+1) = C j+((j+2+R : ℕ) : ℤ)) ∨
      (∃ g : ℕ, 2 ≤ g ∧ C (j+1)*(g : ℤ) = C j) ∨ (C (j+1)).natAbs ≤ 6*T := by
    rcases edge j with ⟨_, _, hp, _, hle⟩ | ⟨_, g, _, _, hadd | hdiv⟩
    · right; right
      have hle' : C (j+1) ≤ (6*T : ℕ) := hle.trans (by exact_mod_cast hs j)
      omega
    · left
      exact ⟨hadd.2.1, by push_cast; linarith [hadd.2.2]⟩
    · exact Or.inr (Or.inl ⟨g, hdiv.1, hdiv.2.2⟩)
  have some_transition {p : ℕ → Prop}
      (step : ∀ j < T, s (j+1) = s j+T ∨ p j) : ∃ j < T, p j := by
    by_contra! none
    have walk (j : ℕ) (hj : j ≤ T) : s j = s 0+j*T := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [(step j (by omega)).resolve_right (none j (by omega)), ih (by omega), Nat.succ_mul]
        omega
    have hw := walk T (by omega)
    have := Nat.mul_pos hT hT
    omega
  have special : ∃ j < T, (∃ g : ℕ, 2 ≤ g ∧ C (j+1)*(g : ℤ) = C j) ∨
      (C (j+1)).natAbs ≤ 6*T := some_transition fun j _ => (coarse j).imp_left And.left

  -- Subtract seven times the slope to make this quantity decrease on additions.
  let W (j : ℕ) := (s j : ℤ)*((j : ℤ)+2+R)-(T : ℤ)*C j
  let Z (j : ℕ) := W j-7*s j
  have zT : Z T = Z 0 := by simp only [Z, W, cT, sT, Nat.cast_zero]; ring
  have effects (j : ℕ) :
      (s (j+1) = s j+T ∧ Z (j+1) ≤ Z j) ∨ (Z (j+1) < Z j ∨ Z (j+1) ≤ 6*(T : ℤ)) := by
    have cap : (s j : ℤ) ≤ 6*(T : ℤ) := by exact_mod_cast hs j
    rcases edge j with ⟨_, hd, hp, _, _⟩ | ⟨_, g, _, _, hadd | hdiv⟩
    · right; right
      simp only [Z, W, hd, Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_sub]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ T by positivity) hp.le]
    · left
      refine ⟨hadd.2.1, ?_⟩
      simp only [Z, W, hadd.2.1, hadd.2.2, Nat.cast_add, Nat.cast_one]
      linarith
    · right
      apply OMA.A262922Finite.offset_div_strict (g := g) (by positivity) hdiv.1
      have hd : (s (j+1) : ℤ)*g = s j := by exact_mod_cast hdiv.2.1
      have hz : (g : ℤ)*Z (j+1) = Z j+s j := by
        simp only [Z, W, Nat.cast_add, Nat.cast_one]
        linear_combination ((j : ℤ)+3+R-7)*hd - (T : ℤ)*hdiv.2.2
      omega
  have hcap (j : ℕ) (hj : j ≤ T) : Z j ≤ 6*(T : ℤ) := by
    apply OMA.A262922Finite.cyclic_cap zT _ _ j hj
    · intro i _
      rcases effects i with hadd | hdiv | hreset
      · exact Or.inl hadd.2
      · exact Or.inl hdiv.le
      · exact Or.inr hreset
    · apply some_transition
      intro i _
      exact (effects i).imp_left And.left
  have hW (j : ℕ) (hj : j < T) :
      (s j : ℤ)*((j : ℤ)+2+R)-(T : ℤ)*C j ≤ 7*(s j : ℤ)+6*(T : ℤ) := by
    have hw := hcap j hj.le
    dsimp only [Z, W] at hw
    linarith
  let S : Fin (T+1) → ℕ := fun j => s j.val
  let B : Fin (T+1) → ℤ := fun j => C j.val
  have bounded (j : Fin (T+1)) :
      S j ≤ 6*T ∧ (B j).natAbs ≤ 3*T*(T+R+2+6*T)+18*T ∧ (S j = 0 → 0 < B j) := by
    refine ⟨hs _, OMA.A262922Finite.intercept_bound (hs 0) cT
      (fun i _ => (coarse i).imp_left And.right) special j.val (by omega), ?_⟩
    intro hz
    change s j.val = 0 at hz
    simpa [B, C, hz] using (show 0 < (x j.val : ℤ) by exact_mod_cast xpos j.val)

  let ordinary (j : Fin T) : Prop :=
    let m : ℤ := (j : ℕ)+2
    let a := B j.castSucc
    let b : ℤ := S j.castSucc
    let δ := a*T-b*m
    let g := a.gcd m
    (∀ k : Fin δ.natAbs, (a+(k.val : ℤ)*b).gcd (m+(k.val : ℤ)*T) = g) ∧
      (if g = 1 then S j.succ = S j.castSucc+T ∧ B j.succ = a+m+R
       else S j.succ*g = S j.castSucc ∧ B j.succ*g = a)
  let propEdge (j : Fin T) : Prop :=
    C j.val*T = (s j.val : ℤ)*(j.val+2 : ℤ)
  have test (j : Fin T) :
      (propEdge j ∧ S j.succ = 0 ∧ 0 < B j.succ ∧
        B j.succ*((S j.castSucc).gcd T : ℤ) = S j.castSucc) ∨
      (¬ propEdge j ∧ ordinary j) := by
    rcases edge j.val with ⟨he, hd, hp, hg, _⟩ | ⟨he, g, _, hg, hstep⟩
    · exact Or.inl ⟨he, hd, hp, hg⟩
    · refine Or.inr ⟨he, ?_⟩
      have base : (C j.val).gcd (j.val+2 : ℤ) = g := by simpa using hg 0
      dsimp only [ordinary, B, S, Fin.val_castSucc, Fin.val_succ]
      rw [base]
      refine ⟨fun k => hg k.val, ?_⟩
      rcases hstep with ⟨hone, hd, hc⟩ | ⟨htwo, hd, hc⟩
      · rw [if_pos hone]; exact ⟨hd, hc⟩
      · rw [if_neg (by omega)]; exact ⟨hd, hc⟩
  constructor
  · by_cases hasReset : ∃ j, propEdge j
    · obtain ⟨q, hq⟩ := hasReset
      have he : C q.val*T = (s q.val : ℤ)*(q.val+2 : ℤ) := hq
      have hp : 0 < s q.val := by
        by_contra! hn
        have hn' : s q.val = 0 := by omega
        have hc := (bounded q.castSucc).2.2 hn'
        change 0 < C q.val at hc
        rw [hn'] at he
        simp only [Nat.cast_zero, zero_mul] at he
        exact (mul_ne_zero hc.ne' (by exact_mod_cast hT.ne' : (T : ℤ) ≠ 0)) he
      have hw := hW q.val q.isLt
      have he' : (s q.val : ℤ)*(R : ℤ) ≤ 7*(s q.val : ℤ)+6*(T : ℤ) := by
        linarith only [hw, he]
      have hspos : (1 : ℤ) ≤ s q.val := by exact_mod_cast hp
      have htpos : (0 : ℤ) ≤ T := by positivity
      by_contra! hbad
      have hbad' : 7*(T : ℤ)+7 < R := by exact_mod_cast hbad
      nlinarith only [he', mul_pos (sub_pos.mpr hbad') (lt_of_lt_of_le zero_lt_one hspos),
        mul_nonneg htpos (sub_nonneg.mpr hspos), htpos]
    · apply OMA.A262922Finite.ordinary_offset_bound hT sT _ hW
      intro j hj
      rcases edge j with hprop | ⟨_, g, hg, hgcd, hadd | hdiv⟩
      · exact False.elim (hasReset ⟨⟨j,hj⟩, hprop.1⟩)
      · exact ⟨g, hg, hgcd, Or.inl ⟨hadd.1, hadd.2.1⟩⟩
      · exact ⟨g, hg, hgcd, Or.inr ⟨hdiv.1, hdiv.2.1⟩⟩
  · refine ⟨S, B, bounded, sT, cT, ?_⟩
    intro j
    rcases test j with ⟨he, hr⟩ | ⟨he, ho⟩
    · dsimp only [B, S, Fin.val_castSucc, Fin.val_succ]
      rw [if_pos (sub_eq_zero.mpr he)]
      exact hr
    · dsimp only [B, S, Fin.val_castSucc, Fin.val_succ]
      rw [if_neg (fun hh => he <| sub_eq_zero.mp hh)]
      exact ho

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262922.main := by
  intro h1 h2 R u hR hu hqp
  obtain ⟨T, N, hT, htail⟩ := hqp
  obtain ⟨hlim, S, B, hb, hs, hc, he⟩ := finite_table_of_period hu hT htail
  by_cases hp : ∃ j : Fin T, B j.castSucc*T = (S j.castSucc : ℤ)*((j : ℕ)+2 : ℤ)
  · exact h2 R T hR hT hlim S B hb hs hc hp he
  · apply h1 R T hR hT hlim S B hb hs hc
    intro j
    have hn : B j.castSucc*T - (S j.castSucc : ℤ)*((j : ℕ)+2 : ℤ) ≠ 0 :=
      fun hz => hp ⟨j, sub_eq_zero.mp hz⟩
    exact ⟨hn, by simpa only [if_neg hn] using he j⟩

end OMA.R_oeis_a262922_R3
