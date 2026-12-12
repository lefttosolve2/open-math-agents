import FormalConjectures.OEIS.«212844»

-- Reduction OeisA212844.conjecture.R3 of Remainder of $2^{n+2}$ modulo $n$
-- Credit: @vovakirdan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Dyadic rescalings of A212844. The construction m = 2^b r - 1 and the simultaneous
progression idea are from @GonShiba-sketch, desk note 1523099. Compare the affine
fixed-point question of @Zihanbubu, note 1124054. Here we use descent through
smaller eventual periods, with no factorization of the period tower needed.

The main unconditional result, grid, finds simultaneous scaled witnesses
for every finite initial segment along a subprogression of ANY prescribed
arithmetic progression of exponents. In particular every finite rectangle
of rows and consecutive exponent offsets occurs after a common shift,
by applying grid to an enlarged initial segment.

What remains is separated into forward propagation of a full finite row
table at large exponents and the repair of a first gap at the last bad
level. Forward propagation need only use one shift d per table. We can
seed every residue class modulo that d using grid. Backward propagation
only needs to deal with failures of the prime construction (compare
@marcusbuffett, R1, for the Fermat step). Neither hypothesis is proved here.
-/
namespace OMA.R_OeisA212844_conjecture_R3
open OeisA212844

lemma power_period (n : ℕ) (hn : 1 < n) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ ∀ x y : ℕ, n ≤ x → n ≤ y →
      x ≡ y [MOD d] → 2 ^ x ≡ 2 ^ y [MOD n] := by
  obtain ⟨e, m, odd, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have mp : 0 < m := by obtain ⟨b, hb⟩ := odd; omega
  have pm : 2 ^ e ≤ n := he.symm ▸ Nat.le_mul_of_pos_right _ mp
  have en : e < n := Nat.lt_two_pow_self.trans_le pm
  have mn : m ≤ n := he.symm ▸ Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ e)
  have lt : m.totient < n := by
    by_cases h : 1 < m
    · exact (Nat.totient_lt m h).trans_le mn
    · simpa [show m = 1 by omega] using hn
  refine ⟨m.totient, Nat.totient_pos.mpr mp, lt, ?_⟩
  intro x y hx hy heq
  rw [he]
  refine (Nat.modEq_and_modEq_iff_modEq_mul (odd.coprime_two_left.pow_left e)).mp ⟨?_, ?_⟩
  · have h (z : ℕ) (hz : n ≤ z) : 2 ^ z ≡ 0 [MOD 2 ^ e] :=
      Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
    exact (h x hx).trans (h y hy).symm
  · by_cases h : 1 < m
    · change 2 ^ x % m = 2 ^ y % m
      rw [Nat.pow_totient_mod h odd.coprime_two_left, Nat.pow_totient_mod (k := y) h
        odd.coprime_two_left, show x % m.totient = y % m.totient from heq]
    · rw [show m = 1 by omega]
      exact Nat.modEq_one

lemma stable_multiple (n : ℕ) (hn : 0 < n) :
    ∃ D : ℕ, 0 < D ∧ n ∣ D ∧ ∀ x y : ℕ, D ≤ x → D ≤ y →
      x ≡ y [MOD D] → 2 ^ x ≡ 2 ^ y [MOD D] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 1 < n
    · obtain ⟨d, hd, lt, period⟩ := power_period n h
      obtain ⟨M, hm, div, stable⟩ := ih d lt hd
      have nD := Nat.le_lcm_left n hm
      have mD := Nat.le_lcm_right M hn
      refine ⟨n.lcm M, hn.trans_le nD, Nat.dvd_lcm_left _ _, ?_⟩
      intro x y hx hy e
      have em := e.of_dvd (Nat.dvd_lcm_right _ _)
      exact Nat.mod_lcm (period x y (nD.trans hx) (nD.trans hy) (em.of_dvd div))
        (stable x y (mD.trans hx) (mD.trans hy) em)
    · rw [show n = 1 by omega]
      exact ⟨1, by decide, dvd_refl _, fun _ _ _ _ _ => Nat.modEq_one⟩

/-- The extra predicate lets us stay in any forward-invariant subset. -/
lemma diagonal (A c : ℕ) (ha : 0 < A) (P : ℕ → Prop)
    (rich : ∀ L, ∃ t, L ≤ t ∧ P t) (step : ∀ t, P t → P (A * 2 ^ t + c))
    (n : ℕ) (hn : 0 < n) (L : ℕ) :
    ∃ t, L ≤ t ∧ P t ∧ t ≡ A * 2 ^ t + c [MOD n] := by
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases h : 1 < n
    · obtain ⟨d, hd, lt, period⟩ := power_period n h
      obtain ⟨x, hx, px, ex⟩ := ih d lt hd (max L n)
      have hg := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left (2 ^ x) ha)
      have hnx : n ≤ x := (le_max_right L n).trans hx
      refine ⟨A * 2 ^ x + c, by omega, step x px, ?_⟩
      exact ((period x _ hnx (by omega) ex).mul_left A).add_right c
    · obtain ⟨x, hx, px⟩ := rich L
      rw [show n = 1 by omega]
      exact ⟨x, hx, px, Nat.modEq_one⟩

lemma free_diagonal {D : ℕ} (hD : 0 < D) (A c L : ℕ) (ha : 0 < A) :
    ∃ t, L ≤ t ∧ t ≡ A * 2 ^ t + c [MOD D] := by
  obtain ⟨t, h, _, e⟩ := diagonal A c ha (fun _ => True)
    (fun l => ⟨l, le_rfl, trivial⟩) (fun _ _ => trivial) D hD L
  exact ⟨t, h, e⟩

/-- Choose the odd cofactor so that A is already a fixed point modulo D. -/
lemma choose_factor (r D A : ℕ) (hr : 0 < r) (hd : 0 < D) (ha : 2 ≤ A) :
    ∃ b m : ℕ, Odd m ∧ r < m ∧ m + 1 = 2 ^ b * r ∧
      A ≡ m * 2 ^ A + (b + 2) [MOD D] := by
  let X := r * 2 ^ A
  let U := (X + 1) * D - X
  have large := Nat.le_mul_of_pos_right (X + 1) hd
  have hu : 0 < U := by dsimp [U]; omega
  have hz : U + X ≡ 0 [MOD D] := by
    rw [show U + X = (X + 1) * D by dsimp [U]; omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left D _)
  let c := A + 2 ^ A - 2
  obtain ⟨b, hb, eb⟩ := free_diagonal hd U c 2 hu
  let m := 2 ^ b * r - 1
  have lim := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have he : m + 1 = 2 ^ b * r := by dsimp [m]; norm_num at lim; omega
  have odd : Odd m := by
    obtain ⟨z, hz⟩ := (show 2 ∣ 2 ^ b * r from dvd_mul_of_dvd_left
      (dvd_pow_self 2 (by omega : b ≠ 0)) _)
    exact ⟨z - 1, by omega⟩
  refine ⟨b, m, odd, by norm_num at lim; omega, he, ?_⟩
  have eb' : b + X * 2 ^ b ≡ c [MOD D] := by
    calc
      _ ≡ U * 2 ^ b + c + X * 2 ^ b [MOD D] := eb.add_right _
      _ = (U + X) * 2 ^ b + c := by ring
      _ ≡ 0 * 2 ^ b + c [MOD D] := (hz.mul_right _).add_right _
      _ = c := by simp
  have sub : X * 2 ^ b = (m + 1) * 2 ^ A := by rw [he]; dsimp [X]; ring
  have e := eb'.add_right 2
  rw [sub, show c + 2 = A + 2 ^ A from Nat.sub_add_cancel (ha.trans (Nat.le_add_right _ _)),
    show b + (m+1) * 2 ^ A + 2 = m * 2 ^ A + (b+2) + 2 ^ A by ring] at e
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e.symm

lemma fixed_hit {r b m v : ℕ} (hr : 0 < r) (ho : Odd m) (hm : r < m)
    (he : m + 1 = 2 ^ b * r) (ev : v ≡ m * 2 ^ v + (b + 2) [MOD m.totient]) :
    a (2 ^ v * m) = 2 ^ v * r := by
  let n := 2 ^ v * m
  have hn : v ≤ n + 2 := by
    have := Nat.lt_two_pow_self (n := v)
    have h : 2 ^ v ≤ n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : 2 ^ (n + 2) ≡ 2 ^ v * r [MOD 2 ^ v] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hn)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have hpow : 2 ^ v ≡ 2 ^ (n + 2 + b) [MOD m] := by
    rw [show n + 2 + b = m * 2 ^ v + (b + 2) by dsimp [n]; ring]
    have gt : 1 < m := by omega
    unfold Nat.ModEq
    rw [Nat.pow_totient_mod gt ho.coprime_two_left,
      Nat.pow_totient_mod (k := m * 2 ^ v + (b + 2)) gt ho.coprime_two_left,
      show v % m.totient = (m * 2 ^ v + (b + 2)) % m.totient from ev]
  have hodd : 2 ^ v * r ≡ 2 ^ (n + 2) [MOD m] := by
    calc
      _ ≡ 2 ^ (n + 2 + b) * r [MOD m] := hpow.mul_right _
      _ = 2 ^ (n + 2) * (m + 1) := by rw [he, pow_add, Nat.mul_assoc]
      _ ≡ 2 ^ (n + 2) * 1 [MOD m] := (show m + 1 ≡ 1 [MOD m] by simp [Nat.ModEq]).mul_left _
      _ = 2 ^ (n + 2) := Nat.mul_one _
  have E := (Nat.modEq_and_modEq_iff_modEq_mul (ho.coprime_two_left.pow_left v)).mp
    ⟨h2, hodd.symm⟩
  exact (show 2 ^ (n + 2) % n = (2 ^ v * r) % n from E).trans
    (Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hm (by positivity)))

/-- Every arithmetic progression has a subprogression of valid exponents.
The cofactor m can be held fixed on the whole subprogression. -/
theorem refine_grid (r k a₀ : ℕ) (hr : 0 < r) (hk : 0 < k) :
    ∃ m v P : ℕ, Odd m ∧ r < m ∧ 0 < P ∧ k ∣ P ∧ a₀ ≤ v ∧ v ≡ a₀ [MOD k] ∧
      ∀ t : ℕ, v ≤ t → t ≡ v [MOD P] → a (2 ^ t * m) = 2 ^ t * r := by
  obtain ⟨D, hd, dk, stable⟩ := stable_multiple k hk
  let A := a₀ + (D + 2) * k
  have large := Nat.le_mul_of_pos_right (D + 2) hk
  have hA : D + 2 ≤ A := by dsimp [A]; omega
  have aA : a₀ ≤ A := Nat.le_add_right _ _
  have ea : A ≡ a₀ [MOD k] := by simp [A, Nat.ModEq]
  obtain ⟨b, m, ho, hm, he, fixA⟩ := choose_factor r D A hr hd (by omega)
  have mp : 0 < m := by omega
  have hφ := Nat.totient_pos.mpr mp
  let Q := fun t => A ≤ t ∧ t ≡ A [MOD D]
  have rich : ∀ L, ∃ t, L ≤ t ∧ Q t := by
    intro L
    refine ⟨A + L * D, ?_, Nat.le_add_right _ _, ?_⟩
    · have := Nat.le_mul_of_pos_right L hd
      omega
    · simp [Nat.ModEq]
  have step : ∀ t, Q t → Q (m * 2 ^ t + (b + 2)) := by
    rintro t ⟨ht, et⟩
    have := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left (2 ^ t) mp)
    exact ⟨by omega, (((stable t A (by omega) (by omega) et).mul_left m).add_right _).trans
      fixA.symm⟩
  obtain ⟨E, epos, dφ, se⟩ := stable_multiple m.totient hφ
  obtain ⟨v, hv, ⟨av, ve⟩, ev⟩ := diagonal m (b+2) mp Q rich step m.totient hφ E
  refine ⟨m, v, k * E, ho, hm, Nat.mul_pos hk epos, dvd_mul_right _ _,
    aA.trans av, (ve.of_dvd dk).trans ea, ?_⟩
  intro t ht et
  have e := et.of_mul_left k
  have p := (se t v (hv.trans ht) hv e).of_dvd dφ
  exact fixed_hit hr ho hm he (((e.of_dvd dφ).trans ev).trans
    ((p.symm.mul_left m).add_right _))

/-- Simultaneous scaling of a whole initial segment, in an arbitrary
subprogression. We retain fixed multipliers for each row. -/
theorem grid (N k a₀ : ℕ) (hk : 0 < k) :
    ∃ v P : ℕ, 0 < P ∧ k ∣ P ∧ a₀ ≤ v ∧ v ≡ a₀ [MOD k] ∧
      ∀ r : ℕ, 0 < r → r ≤ N → ∃ m : ℕ, Odd m ∧ r < m ∧
        ∀ t : ℕ, v ≤ t → t ≡ v [MOD P] → a (2 ^ t * m) = 2 ^ t * r := by
  induction N with
  | zero => exact ⟨a₀, k, hk, dvd_refl _, le_rfl, Nat.ModEq.refl _, by intros; omega⟩
  | succ N ih =>
    obtain ⟨v, P, hp, dp, av, ev, all⟩ := ih
    obtain ⟨m, w, Q, ho, hm, hq, dq, vw, ew, last⟩ :=
      refine_grid (N + 1) P v (by omega) hp
    refine ⟨w, Q, hq, dvd_trans dp dq, av.trans vw, (ew.of_dvd dp).trans ev, ?_⟩
    intro r hr hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · subst r
      exact ⟨m, ho, hm, last⟩
    obtain ⟨s, os, rs, line⟩ := all r hr (by omega)
    exact ⟨s, os, rs, fun t ht et => line t (vw.trans ht) ((et.of_dvd dq).trans ew)⟩

lemma prime_row (v r p : ℕ) (hp : p.Prime) (hr : r < p)
    (e : 2 ^ (2 ^ v + 2 - v) ≡ r [MOD p]) :
    ∃ n : ℕ, 0 < n ∧ a n = 2 ^ v * r := by
  have pos := Nat.mul_pos (by positivity : 0 < 2 ^ v) hp.pos
  have lt : 2 ^ v * r < 2 ^ v * p := Nat.mul_lt_mul_of_pos_left hr (by positivity)
  have vn := Nat.lt_two_pow_self (n := v)
  have vn' := Nat.le_mul_of_pos_right (2 ^ v) hp.pos
  have h2 : 2 ^ (2 ^ v * p + 2) ≡ 2 ^ v * r [MOD 2 ^ v] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega : v ≤ 2 ^ v * p + 2))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have eq : 2 ^ (2 ^ v * p + 2) ≡ 2 ^ (2 ^ v + 2) [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [pow_add, pow_add, Nat.mul_comm (2 ^ v) p, pow_mul, ZMod.pow_card]
  have low := e.mul_left (2 ^ v)
  rw [← pow_add, Nat.add_sub_of_le (by omega : v ≤ 2 ^ v + 2)] at low
  by_cases odd : p = 2
  · subst p
    have hpos : 0 < 2 ^ v + 2 - v := by omega
    have ez := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 hpos.ne')
    have : r = 0 := (e.symm.trans ez).eq_of_lt_of_lt hr (by decide)
    exact ⟨1, by decide, by simp [this, OeisA212844.a_1]⟩
  have cop := (hp.odd_of_ne_two odd).coprime_two_left.pow_left v
  have both := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h2, eq.trans low⟩
  exact ⟨_, pos, (show 2 ^ (2 ^ v * p + 2) % (2 ^ v * p) =
    (2 ^ v * r) % (2 ^ v * p) from both).trans (Nat.mod_eq_of_lt lt)⟩

/-- Forward stability of complete finite tables, only beyond a cutoff.
Both the shift and the cutoff may depend on the number of rows. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ d L : ℕ, 0 < d ∧ ∀ v : ℕ, L ≤ v →
    (∀ r : ℕ, 0 < r → r ≤ N → ∃ n : ℕ, 0 < n ∧ a n = 2 ^ v * r) →
    ∀ r : ℕ, 0 < r → r ≤ N → ∃ n : ℕ, 0 < n ∧ a n = 2 ^ (v + d) * r

/-- Fill only the first gap at the last incomplete level of a finite table,
and only in the absence of a prime witness. -/
def H2 : Prop :=
  ∀ v r : ℕ, 0 < r →
    (∀ p : ℕ, p.Prime → r < p → ¬ 2 ^ (2 ^ v + 2 - v) ≡ r [MOD p]) →
    (∀ i : ℕ, 0 < i → i < r → ∃ n : ℕ, 0 < n ∧ a n = 2 ^ v * i) →
    (∀ w : ℕ, v < w → ∀ i : ℕ, 0 < i → i ≤ r → ∃ n : ℕ, 0 < n ∧ a n = 2 ^ w * i) →
    ∃ n : ℕ, 0 < n ∧ a n = 2 ^ v * r

lemma forward (h : H1) (N : ℕ) :
    ∃ M : ℕ, ∀ t : ℕ, M ≤ t → ∀ r : ℕ, 0 < r → r ≤ N →
      ∃ n : ℕ, 0 < n ∧ a n = 2 ^ t * r := by
  obtain ⟨d, L, hd, step⟩ := h N
  let full := fun t : ℕ => ∀ r : ℕ, 0 < r → r ≤ N →
    ∃ n : ℕ, 0 < n ∧ a n = 2 ^ t * r
  have seeds (s : ℕ) : ∃ v, L ≤ v ∧ v ≡ s [MOD d] ∧ full v := by
    obtain ⟨v, _, _, _, hv, ev, all⟩ := grid N d (s + L * d) hd
    have := Nat.le_mul_of_pos_right L hd
    refine ⟨v, by omega, ev.trans (by simp [Nat.ModEq]), ?_⟩
    intro r hr hn
    obtain ⟨m, _, hm, line⟩ := all r hr hn
    exact ⟨_, Nat.mul_pos (by positivity) (show 0 < m by omega), line v le_rfl (Nat.ModEq.refl _)⟩
  choose v hv ev good using seeds
  refine ⟨(Finset.range d).sup v, ?_⟩
  intro t ht
  let s := t % d
  have vt := le_trans (Finset.le_sup (f := v) (Finset.mem_range.mpr (Nat.mod_lt t hd))) ht
  have e : v s ≡ t [MOD d] := (ev s).trans (Nat.mod_modEq t d)
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' vt).mp e
  have aux (i : ℕ) : full (v s + d * i) := by
    induction i with
    | zero => simpa using good s
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact step _ ((hv s).trans (Nat.le_add_right _ _)) ih
  have et : v s + d * j = t := by rw [← hj]; exact Nat.add_sub_of_le vt
  exact et ▸ aux j

lemma backward (h : H2) {N v : ℕ}
    (above : ∀ t : ℕ, v < t → ∀ r : ℕ, 0 < r → r ≤ N →
      ∃ n : ℕ, 0 < n ∧ a n = 2 ^ t * r) :
    ∀ r : ℕ, 0 < r → r ≤ N → ∃ n : ℕ, 0 < n ∧ a n = 2 ^ v * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hn
    by_cases small : ∀ p : ℕ, p.Prime → r < p → ¬ 2 ^ (2 ^ v + 2 - v) ≡ r [MOD p]
    · exact h v r hr small (fun i hi lt => ih i lt hi (by omega))
        (fun w hw i hi le => above w hw i hi (by omega))
    · push Not at small
      obtain ⟨p, hp, rp, e⟩ := small
      exact prime_row v r p hp rp e

theorem main : H1 → H2 → type_of% @OeisA212844.conjecture := by
  intro h₁ h₂ k
  by_cases hk : k = 0
  · exact ⟨1, le_rfl, OeisA212844.a_1.trans hk.symm⟩
  obtain ⟨M, hm⟩ := forward h₁ k
  induction M with
  | zero =>
    obtain ⟨n, hn, e⟩ := hm 0 le_rfl k (by omega) le_rfl
    exact ⟨n, hn, by simpa using e⟩
  | succ M ih =>
    apply ih
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with e | lt
    · subst t
      exact backward h₂ hm
    · exact hm t lt
end OMA.R_OeisA212844_conjecture_R3
