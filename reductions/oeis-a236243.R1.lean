import OMAStatements.S_oeis_a236243

-- Reduction oeis-a236243.R1 of OEIS A236243.
-- Credit: @sunidhiashtekar.
-- The canonical partners and the odd-coverage approach were described by
-- @samuelmichelich in desk note #1606000. A second least-partner construction
-- handles the positive Pell cases, leaving only the negative Pell endpoints.

namespace OMA.R_oeis_a236243_R1

open OMA.S_oeis_a236243

private theorem partner_symm {x y : ℕ} (h : PythPair x y) : PythPair y x := by
  obtain ⟨z, hz, h | h | h⟩ := h
  · exact ⟨z, hz, Or.inl ((add_comm _ _).trans h)⟩
  · exact ⟨z, hz, Or.inr (Or.inr h)⟩
  · exact ⟨z, hz, Or.inr (Or.inl h)⟩

private theorem prefix_values_distinct {a : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1)))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (h k (by omega)).1.2.1 i (by omega)

/-- If the current value is the least positive partner of two distinct
larger vertices, the greedy prefix always has a next step. -/
theorem has_unused_partner_of_two_least {a : ℕ → ℕ} {n u v : ℕ}
    (hprefix : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) (hu : a n < u) (hv : a n < v) (huv : u ≠ v)
    (hlu : IsLeast {m : ℕ | 0 < m ∧ PythPair u m} (a n))
    (hlv : IsLeast {m : ℕ | 0 < m ∧ PythPair v m} (a n)) :
    ∃ m : ℕ, 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m := by
  have hprevious {p i : ℕ} (hp : a n < p) (hl : IsLeast {m : ℕ | 0 < m ∧ PythPair p m} (a n))
      (hi : i ≤ n) (hip : a i = p) : i + 1 = n := by
    have hin : i < n := by
      rcases hi.lt_or_eq with h | rfl
      · exact h
      · omega
    have h := hprefix i hin
    have ha : a n ≤ a (i + 1) := hl.2 ⟨h.1.1, hip ▸ h.1.2.2⟩
    have hb : a (i + 1) ≤ a n :=
      h.2 ⟨hl.1.1, fun j hj => prefix_values_distinct hprefix (hj.trans_lt hin) le_rfl, hip.symm ▸ hl.1.2⟩
    by_contra! hne
    exact prefix_values_distinct hprefix (by omega : i + 1 < n) le_rfl (le_antisymm hb ha)
  by_contra! hclosed
  have hused (p : ℕ) (hp : a n < p) (hl : IsLeast {m : ℕ | 0 < m ∧ PythPair p m} (a n)) :
      ∃ i ≤ n, a i = p := by
    by_contra! h
    exact hclosed p (by omega) h (partner_symm hl.1.2)
  obtain ⟨i, hi, hiu⟩ := hused u hu hlu
  obtain ⟨j, hj, hjv⟩ := hused v hv hlv
  have heq : i = j := by
    have h₁ := hprevious hu hlu hi hiu
    have h₂ := hprevious hv hlv hj hjv
    omega
  exact huv (hiu.symm.trans (heq ▸ hjv))

private theorem square_between_impossible {r a : ℕ}
    (hlo : r ^ 2 < a ^ 2) (hhi : a ^ 2 < (r + 1) ^ 2) : False := by
  rcases le_or_gt a r with h | h
  · exact (not_le_of_gt hlo) (Nat.pow_le_pow_left h 2)
  · exact (not_le_of_gt hhi) (Nat.pow_le_pow_left (show r + 1 ≤ a by omega) 2)

private theorem not_square_of_three_factor {a t c : ℕ} (hc : c % 3 = 1)
    (heq : a ^ 2 = 3 * (t ^ 2 + c)) : False := by
  have h3 : 3 ∣ a := (show Nat.Prime 3 by decide).dvd_of_dvd_pow
    (heq ▸ dvd_mul_right _ _)
  obtain ⟨b, rfl⟩ := h3
  have hp : t ^ 2 + c = 3 * b ^ 2 := by nlinarith only [heq]
  have hres : (t ^ 2 + c) % 3 = 0 := by rw [hp, Nat.mul_mod_right]
  rw [Nat.add_mod, hc, pow_two, Nat.mul_mod t t] at hres
  have ht : t % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : t % 3 <;> norm_num [h] at hres

/-- A positive Pell endpoint `4*t`, with `w² = 8*t²+1`, has `2*t²+2` as a
partner and is the least positive partner of that vertex. -/
theorem positive_pell_extra_partner (t w : ℕ) (ht : 6 ≤ t) (hw : w ^ 2 = 8 * t ^ 2 + 1) :
    IsLeast {a : ℕ | 0 < a ∧ PythPair (2 * t ^ 2 + 2) a} (4 * t) := by
  let v := 2 * t ^ 2 + 2
  have hlarge : 4 * t < v := by
    have h := Nat.mul_le_mul_left t (show 2 ≤ t by omega)
    dsimp [v]
    nlinarith only [h]
  have hwlarge : 6 ≤ w := by
    by_contra! h
    have hb := Nat.pow_le_pow_left (show w ≤ 5 by omega) 2
    have ht2 := Nat.pow_le_pow_left ht 2
    norm_num at hb ht2
    omega
  have hgap : (v - 4) ^ 2 + (4 * t) ^ 2 = v ^ 2 := by
    let u := v - 4
    have hv : v = u + 4 := by dsimp [u]; omega
    have hpoly : (v - 4) ^ 2 + 8 * v = v ^ 2 + 16 := by
      change u ^ 2 + 8 * v = v ^ 2 + 16
      rw [hv]
      ring
    dsimp [v] at hpoly ⊢
    nlinarith only [hpoly]
  refine ⟨⟨by omega, ⟨v - 4, by omega, Or.inr (Or.inr ?_)⟩⟩, ?_⟩
  · exact (add_comm _ _).trans hgap
  · rintro a ⟨ha, z, hz, hor⟩
    by_contra! hlt
    have haSq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    have hvSq := Nat.pow_lt_pow_left (hlt.trans hlarge) (by decide : 2 ≠ 0)
    rcases hor with h | h | h
    · change v ^ 2 + a ^ 2 = z ^ 2 at h
      have hvz : v < z := by
        by_contra! hn
        have hp := Nat.pow_le_pow_left hn 2
        have hpos := pow_pos ha 2
        omega
      let d := z - v
      have heq : z = v + d := by dsimp [d]; omega
      have hd₁ : 1 ≤ d := by dsimp [d]; omega
      have hd₂ : d ≤ 3 := by
        by_contra! hn
        have hmv := Nat.pow_le_pow_left (show v + 4 ≤ z by omega) 2
        dsimp [v] at hmv h
        nlinarith only [hmv, h, haSq]
      have hdiff : a ^ 2 = 2 * v * d + d ^ 2 := by
        rw [heq, add_sq v d] at h
        omega
      interval_cases d
      · apply square_between_impossible (r := 2 * t) (a := a)
        · dsimp [v] at hdiff
          nlinarith only [hdiff]
        · dsimp [v] at hdiff
          nlinarith only [hdiff, ht]
      · apply square_between_impossible (r := w) (a := a)
        · dsimp [v] at hdiff
          nlinarith only [hdiff, hw]
        · dsimp [v] at hdiff
          nlinarith only [hdiff, hw, hwlarge]
      · apply not_square_of_three_factor (t := 2 * t) (c := 7) (by decide)
        dsimp [v] at hdiff
        nlinarith only [hdiff]
    · change v ^ 2 + z ^ 2 = a ^ 2 at h
      omega
    · change a ^ 2 + z ^ 2 = v ^ 2 at h
      have hzv : z < v := by
        by_contra! hn
        have hp := Nat.pow_le_pow_left hn 2
        have hpos := pow_pos ha 2
        omega
      let d := v - z
      have heq : v = z + d := by dsimp [d]; omega
      have hd₁ : 1 ≤ d := by dsimp [d]; omega
      have hd₂ : d ≤ 3 := by
        by_contra! hn
        have hmv := Nat.pow_le_pow_left (show z ≤ v - 4 by omega) 2
        omega
      have hdiff : a ^ 2 + d ^ 2 = 2 * v * d := by
        rw [heq] at h ⊢
        nlinarith only [h]
      interval_cases d
      · apply square_between_impossible (r := 2 * t) (a := a)
        · dsimp [v] at hdiff
          nlinarith only [hdiff]
        · dsimp [v] at hdiff
          nlinarith only [hdiff, ht]
      · apply square_between_impossible (r := w) (a := a)
        · dsimp [v] at hdiff
          nlinarith only [hdiff, hw]
        · dsimp [v] at hdiff
          nlinarith only [hdiff, hw, hwlarge]
      · apply not_square_of_three_factor (t := 2 * t) (c := 1) (by decide)
        dsimp [v] at hdiff
        nlinarith only [hdiff]

private theorem square_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt a (by decide : 0 < 8)
  rw [pow_two, Nat.mul_mod a a]
  interval_cases a % 8 <;> decide

theorem even_half_canonical_partner (t : ℕ) (ht : 2 ≤ t) :
    IsLeast {a : ℕ | 0 < a ∧ PythPair (4 * t ^ 2 - 1) a} (4 * t) := by
  let v := 4 * t ^ 2 - 1
  have hsize : v + 1 = 4 * t ^ 2 := by
    have h := Nat.pow_le_pow_left ht 2
    dsimp [v]
    omega
  have hlarge : 4 * t < v := by
    have h := Nat.mul_le_mul_left t ht
    nlinarith only [h, hsize, ht]
  have hgap : v ^ 2 + (4 * t) ^ 2 = (v + 2) ^ 2 := by nlinarith only [hsize]
  refine ⟨⟨by omega, ⟨v + 2, by omega, Or.inl hgap⟩⟩, ?_⟩
  rintro a ⟨ha, z, hz, h | h | h⟩ <;> by_contra! hlt
  · change v ^ 2 + a ^ 2 = z ^ 2 at h
    have haSq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    have hvz : v < z := by
      by_contra! hn
      have hp := Nat.pow_le_pow_left hn 2
      have hpos := pow_pos ha 2
      omega
    have heq : z = v + 1 := by
      by_contra! hn
      have hmv := Nat.pow_le_pow_left (show v + 2 ≤ z by omega) 2
      omega
    have hsq : a ^ 2 + 1 = 8 * t ^ 2 := by
      rw [heq] at h
      nlinarith only [h, hsize]
    have hmod := congrArg (· % 8) hsq
    rw [Nat.add_mod, Nat.mul_mod_right] at hmod
    rcases square_mod_eight a with hr | hr | hr <;> simp [hr] at hmod
  · change v ^ 2 + z ^ 2 = a ^ 2 at h
    have hvSq := Nat.pow_lt_pow_left (hlt.trans hlarge) (by decide : 2 ≠ 0)
    omega
  · change a ^ 2 + z ^ 2 = v ^ 2 at h
    have haSq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    have hzv : z < v := by
      by_contra! hn
      have hp := Nat.pow_le_pow_left hn 2
      have hpos := pow_pos ha 2
      omega
    let d := v - z
    have heq : v = z + d := by dsimp [d]; omega
    have hd₁ : 1 ≤ d := by dsimp [d]; omega
    have hd₂ : d ≤ 2 := by
      by_contra! hn
      have hmv := Nat.pow_le_pow_left (show z ≤ v - 3 by omega) 2
      let u := v - 3
      have hv : v = u + 3 := by dsimp [u]; omega
      have hwide : (v - 3) ^ 2 + (4 * t) ^ 2 ≤ v ^ 2 := by
        change u ^ 2 + (4 * t) ^ 2 ≤ v ^ 2
        have ht2 := Nat.pow_le_pow_left ht 2
        rw [hv]
        nlinarith only [hv, hsize, ht2]
      omega
    have hdiff : a ^ 2 + d ^ 2 = 2 * v * d := by
      rw [heq] at h ⊢
      nlinarith only [h]
    interval_cases d
    · have hsq : a ^ 2 + 3 = 8 * t ^ 2 := by nlinarith only [hdiff, hsize]
      have hmod := congrArg (· % 8) hsq
      rw [Nat.add_mod, Nat.mul_mod_right] at hmod
      rcases square_mod_eight a with hr | hr | hr <;> simp [hr] at hmod
    · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 4 * t ≠ 0)
      change 4 * t = u + 1 at hu
      have huSq : (u + 1) ^ 2 = (4 * t) ^ 2 := congrArg (fun x : ℕ => x ^ 2) hu.symm
      apply square_between_impossible (r := u) (a := a)
      · nlinarith only [hdiff, hsize, hu, ht, huSq]
      · rwa [huSq]

/-- In a greedy prefix, a positive Pell endpoint `4*t` with `t ≥ 6` always
admits another step. -/
theorem positive_pell_endpoint_extends {a : ℕ → ℕ} {n t w : ℕ}
    (hprefix : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) (ht : 6 ≤ t) (hw : w ^ 2 = 8 * t ^ 2 + 1)
    (hx : a n = 4 * t) : ∃ m : ℕ, 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m := by
  have ht2 := Nat.pow_le_pow_left ht 2
  have ht_mul := Nat.mul_le_mul_left t (show 2 ≤ t by omega)
  have hbase : 4 * t + 1 < 4 * t ^ 2 := by nlinarith only [ht, ht_mul]
  have hu : 4 * t < 4 * t ^ 2 - 1 := by omega
  have hv : 4 * t < 2 * t ^ 2 + 2 := by nlinarith only [ht_mul]
  have hne : 4 * t ^ 2 - 1 ≠ 2 * t ^ 2 + 2 := by omega
  exact has_unused_partner_of_two_least hprefix (by rwa [hx]) (by rwa [hx]) hne
    (by rw [hx]; exact even_half_canonical_partner t (by omega))
    (by rw [hx]; exact positive_pell_extra_partner t w ht hw)

private theorem least_partner_of_gap_bounds {x v d : ℕ}
    (hx : 0 < x) (hxv : x < v)
    (hpair : PythPair v x)
    (hdown : (v-d)^2 + x^2 ≤ v^2) (hup : v^2 + x^2 ≤ (v+d)^2)
    (shortDown : ∀ y e : ℕ, 0 < y → y < x → 0 < e → e < d → y^2 + e^2 ≠ 2*v*e)
    (shortUp : ∀ y e : ℕ, 0 < y → y < x → 0 < e → e < d → y^2 ≠ 2*v*e + e^2) :
    IsLeast {y : ℕ | 0 < y ∧ PythPair v y} x := by
  refine ⟨⟨hx,hpair⟩, ?_⟩
  rintro y ⟨hy,z,hz,heq | heq | heq⟩ <;> by_contra! hsmall
  · have hy2 := Nat.pow_lt_pow_left hsmall (by decide : 2 ≠ 0)
    have hvz : v < z := by
      by_contra! h
      have hs := Nat.pow_le_pow_left h 2
      have hp := pow_pos hy 2
      omega
    let e := z - v
    have hze : z = v + e := by dsimp [e]; omega
    have he : 0 < e := by dsimp [e]; omega
    have hed : e < d := by
      by_contra! h
      have hs := Nat.pow_le_pow_left (show v + d ≤ z by omega) 2
      omega
    apply shortUp y e hy hsmall he hed
    rw [hze, add_sq v e] at heq
    omega
  · have hs := Nat.pow_lt_pow_left (hsmall.trans hxv) (by decide : 2 ≠ 0)
    omega
  · have hy2 := Nat.pow_lt_pow_left hsmall (by decide : 2 ≠ 0)
    have hzv : z < v := by
      by_contra! h
      have hs := Nat.pow_le_pow_left h 2
      have hp := pow_pos hy 2
      omega
    let e := v - z
    have hve : v = z + e := by dsimp [e]; omega
    have he : 0 < e := by dsimp [e]; omega
    have hed : e < d := by
      by_contra! h
      have hs := Nat.pow_le_pow_left (show z ≤ v - d by omega) 2
      omega
    apply shortDown y e hy hsmall he hed
    rw [hve] at heq ⊢
    nlinarith only [heq]

private theorem expansion_down {v d : ℕ} (hv : d ≤ v) :
    (v-d)^2 + 2*v*d = v^2+d^2 := by
  let z := v-d
  have h : v = z+d := by dsimp [z]; omega
  change z^2 + 2*v*d = v^2+d^2
  rw [h]
  ring

private theorem odd_canonical_least (t : ℕ) (ht : 1 ≤ t) (b : Bool) :
    IsLeast {y : ℕ | 0 < y ∧ PythPair (2*t^2+2*t+b.toNat) y} (2*t+1) := by
  let x := 2*t+1
  let u := 2*t^2+2*t
  let v := u + b.toNat
  have hcentral : x^2 = 2*u+1 := by dsimp [x,u]; ring
  have hu : 4 ≤ u := by
    have ht2 := Nat.pow_le_pow_left ht 2
    dsimp [u]
    omega
  have hxv : x < v := by
    dsimp [x,v,u]
    have ht2 := Nat.pow_le_pow_left ht 2
    omega
  have hv : u ≤ v ∧ v ≤ u+1 := by cases b <;> simp [v]
  have hclose : u^2 + x^2 = (u+1)^2 := by nlinarith only [hcentral]
  have hpair : PythPair v x := by
    cases b
    · exact ⟨u+1, by omega, Or.inl hclose⟩
    · exact ⟨u, by omega, Or.inr (Or.inr ((add_comm _ _).trans hclose))⟩
  apply least_partner_of_gap_bounds (v := v) (d := 2) (by dsimp [x]; omega) hxv hpair
  · have hshape := expansion_down (show 2 ≤ v by omega)
    nlinarith only [hshape, hcentral, hv.1, hu]
  · nlinarith only [hcentral, hv.1]
  · intro y e hy hsmall he he2
    have heq : e=1 := by omega
    subst e
    have hxy : x = 2*t+1 := rfl
    have hy2 := Nat.pow_le_pow_left (show y ≤ 2*t by omega) 2
    have htpos : 1 ≤ t := ht
    dsimp [u] at hv hcentral
    norm_num
    intro h
    nlinarith only [h, hy2, hv.1, htpos]
  · intro y e hy hsmall he he2
    have heq : e=1 := by omega
    subst e
    have hy2 := Nat.pow_lt_pow_left hsmall (by decide : 2 ≠ 0)
    norm_num
    intro h
    nlinarith only [h, hy2, hcentral, hv.1]

private theorem sq_mod_eight (a : ℕ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
  have hb := Nat.mod_lt a (by decide : 0 < 8)
  rw [pow_two, Nat.mul_mod a a]
  interval_cases a%8 <;> decide

private theorem double_sq_mod_eight (a : ℕ) : (2*a^2)%8=0 ∨ (2*a^2)%8=2 := by
  rw [Nat.mul_mod 2 (a^2) 8]
  rcases sq_mod_eight a with h | h | h <;> simp [h]

private theorem canonical_plus_least (s : ℕ) (hs : 3 ≤ s)
    (hPell : ¬∃ w : ℕ, w^2 = 2*s^2+1) :
    IsLeast {y : ℕ | 0 < y ∧ PythPair (s^2+1) y} (2*s) := by
  let v := s^2+1
  have hs2 := Nat.pow_le_pow_left hs 2
  have hss := Nat.mul_le_mul_left s hs
  have hv : 2*s < v := by dsimp [v]; nlinarith only [hss,hs]
  have hsize : v = s^2+1 := rfl
  have hpair : PythPair v (2*s) := by
    refine ⟨s^2-1, by omega, Or.inr (Or.inr ?_)⟩
    have heq : s^2-1+1=s^2 := by omega
    nlinarith only [heq,hsize]
  apply least_partner_of_gap_bounds (v := v) (d := 2) (by omega) hv hpair
  · have hshape := expansion_down (show 2 ≤ v by omega)
    nlinarith only [hshape,hsize]
  · nlinarith only [hsize]
  · intro y e hy hxy he he2 hbad
    have : e=1 := by omega
    subst e
    apply hPell
    exact ⟨y, by nlinarith only [hbad,hsize]⟩
  · intro y e hy hxy he he2 hbad
    have : e=1 := by omega
    subst e
    have h : y^2 = 2*s^2+3 := by nlinarith only [hbad,hsize]
    have hmod := congrArg (·%8) h
    change y^2%8 = (2*s^2+3)%8 at hmod
    rw [Nat.add_mod] at hmod
    rcases double_sq_mod_eight s with hs0 | hs2
    all_goals rcases sq_mod_eight y with hy0 | hy1 | hy4 <;> simp_all

private theorem canonical_minus_least (s : ℕ) (hs : 3 ≤ s)
    (hPell : ¬∃ w : ℕ, w^2+1 = 2*s^2) :
    IsLeast {y : ℕ | 0 < y ∧ PythPair (s^2-1) y} (2*s) := by
  let v := s^2-1
  have hs2 := Nat.pow_le_pow_left hs 2
  have hss := Nat.mul_le_mul_left s hs
  have hsize : v+1 = s^2 := by dsimp [v]; omega
  have hvbig : 3 ≤ v := by omega
  have hv : 2*s < v := by nlinarith only [hss,hs,hsize]
  have hpair : PythPair v (2*s) := by
    refine ⟨s^2+1, by omega, Or.inl ?_⟩
    have h : s^2+1=v+2 := by omega
    rw [h]
    nlinarith only [hsize]
  apply least_partner_of_gap_bounds (v := v) (d := 3) (by omega) hv hpair
  · have hshape := expansion_down hvbig
    nlinarith only [hshape,hsize,hs2]
  · nlinarith only [hsize,hs2]
  · intro y e hy hxy he he3 hbad
    interval_cases e
    · have h : y^2+3 = 2*s^2 := by nlinarith only [hbad,hsize]
      have hmod := congrArg (·%8) h
      change (y^2+3)%8 = (2*s^2)%8 at hmod
      rw [Nat.add_mod] at hmod
      rcases double_sq_mod_eight s with hs0 | hs2
      all_goals rcases sq_mod_eight y with hy0 | hy1 | hy4 <;> simp_all
    · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*s ≠ 0)
      change 2*s=a+1 at ha
      have hsq : (a+1)^2=(2*s)^2 := congrArg (fun n : ℕ => n^2) ha.symm
      have hy2 := Nat.pow_le_pow_left (show y ≤ a by omega) 2
      nlinarith only [hbad,hsize,ha,hsq,hy2,hs]
  · intro y e hy hxy he he3 hbad
    interval_cases e
    · exact hPell ⟨y, by nlinarith only [hbad,hsize]⟩
    · have hy2 := Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)
      nlinarith only [hbad,hsize,hy2]

private theorem odd_double_square_mod_eight {s : ℕ} (hs : s % 2 = 1) : (2*s^2)%8 = 2 := by
  have h2 : s^2%2=1 := by simp [pow_two,Nat.mul_mod s s 2,hs]
  have h := Nat.mod_mod_of_dvd (s^2) (by decide : 2 ∣ 8)
  have h8 : s^2%8=1 := by rcases sq_mod_eight s with h0|h1|h4 <;> simp_all
  rw [Nat.mul_mod 2 (s^2) 8,h8]

private theorem even_no_negative_pell (t : ℕ) : ¬∃ w : ℕ, w^2+1=2*(2*t)^2 := by
  rintro ⟨w,hw⟩
  have h : w^2+1=8*t^2 := by nlinarith only [hw]
  have hmod := congrArg (·%8) h
  change (w^2+1)%8=(8*t^2)%8 at hmod
  rw [Nat.add_mod,Nat.mul_mod_right] at hmod
  rcases sq_mod_eight w with h8|h8|h8 <;> simp [h8] at hmod

private theorem odd_no_positive_pell {s : ℕ} (hs : s%2=1) : ¬∃ w : ℕ, w^2=2*s^2+1 := by
  rintro ⟨w,hw⟩
  have hmod := congrArg (·%8) hw
  change w^2%8=(2*s^2+1)%8 at hmod
  rw [Nat.add_mod, odd_double_square_mod_eight hs] at hmod
  rcases sq_mod_eight w with h8|h8|h8 <;> simp [h8] at hmod

private theorem small_positive_pell_impossible {t w : ℕ} (ht : 2 ≤ t) (hb : t < 6)
    (hw : w^2=8*t^2+1) : False := by
  have hwle : w ≤ 15 := by
    by_contra! hn
    have hl := Nat.pow_le_pow_left (show 16 ≤ w by omega) 2
    have hu := Nat.pow_le_pow_left (show t ≤ 5 by omega) 2
    norm_num at hl hu
    omega
  interval_cases t <;> interval_cases w <;> omega

/-- Except for the initial vertex `4`, the only endpoints for which the two
least-partner argument can fail solve the negative Pell equation. -/
theorem extends_outside_negative_pell {a : ℕ → ℕ} {n : ℕ}
    (hprefix : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) (hx : 3 ≤ a n) (hfour : a n ≠ 4)
    (hnPell : ¬ ∃ s w : ℕ, a n=2*s ∧ s%2=1 ∧ w^2+1=2*s^2) :
    ∃ m : ℕ, 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m := by
  by_cases hpar : a n%2=0
  · let s := a n / 2
    have ha : a n=2*s := by dsimp [s]; omega
    have hs : 3 ≤ s := by omega
    have hs2 := Nat.pow_le_pow_left hs 2
    have hmul := Nat.mul_le_mul_left s hs
    have hminus : a n < s^2-1 := by
      have h : 2*s+1<s^2 := by nlinarith only [hmul,hs]
      omega
    have hplus : a n < s^2+1 := by nlinarith only [hmul,hs,ha]
    have hne : s^2-1 ≠ s^2+1 := by omega
    have hnp : ¬∃ w : ℕ, w^2+1=2*s^2 := by
      by_cases hse : s%2=0
      · have he : s=2*(s/2) := by omega
        rw [he]
        exact even_no_negative_pell _
      · rintro ⟨w,hw⟩
        exact hnPell ⟨s,w,ha,by omega,hw⟩
    by_cases hpp : ∃ w : ℕ, w^2=2*s^2+1
    · have hse : s%2=0 := by
        by_contra! he
        exact odd_no_positive_pell (by omega : s%2=1) hpp
      let t := s/2
      have hst : s=2*t := by dsimp [t]; omega
      obtain ⟨w,hw⟩ := hpp
      have hw' : w^2=8*t^2+1 := by rw [hst] at hw; nlinarith only [hw]
      have ht : 6 ≤ t := by
        by_contra! ht
        exact small_positive_pell_impossible (by omega) ht hw'
      exact positive_pell_endpoint_extends hprefix ht hw' (by omega)
    · exact has_unused_partner_of_two_least hprefix hminus hplus hne
        (ha ▸ canonical_minus_least s hs hnp)
        (ha ▸ canonical_plus_least s hs hpp)
  · let t := a n/2
    have ha : a n=2*t+1 := by dsimp [t]; omega
    have ht : 1 ≤ t := by omega
    have ht2 := Nat.pow_le_pow_left ht 2
    have h₀ := odd_canonical_least t ht false
    have h₁ := odd_canonical_least t ht true
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h₀ h₁
    exact has_unused_partner_of_two_least hprefix
      (by omega : a n < 2*t^2+2*t) (by omega : a n < 2*t^2+2*t+1) (by omega)
      (ha ▸ h₀) (ha ▸ h₁)

private theorem leg_at_least_three {x y z : ℕ} (hx : 0<x) (hy : 0<y)
    (hsq : x^2+y^2=z^2) : 3≤x := by
  by_contra! hsmall
  have hx2 := Nat.pow_le_pow_left (show x≤2 by omega) 2
  have hzy : y<z := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn 2
    have hpos := pow_pos hx 2
    omega
  by_cases hyone : y=1
  · subst y
    have hz3 : z<3 := by
      by_contra! hn
      have hl := Nat.pow_le_pow_left hn 2
      omega
    interval_cases x <;> interval_cases z <;> omega
  · have hle := Nat.pow_le_pow_left (show y+1≤z by omega) 2
    nlinarith only [hx2,hsq,hle,show 2≤y by omega]

private theorem positive_partner_at_least_three {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hp : PythPair x y) : 3≤x := by
  obtain ⟨z,hz,h | h | h⟩ := hp
  · exact leg_at_least_three hx hy h
  · exact leg_at_least_three hx hz h
  · have hy3 := leg_at_least_three hy hz h
    by_contra! hsmall
    have hx2 := Nat.pow_le_pow_left (show x≤2 by omega) 2
    have hy2 := Nat.pow_le_pow_left hy3 2
    omega

private theorem no_self_pair_at_three : ¬ PythPair 3 3 := by
  rintro ⟨z,hz,h|h|h⟩
  · have hz5 : z<5 := by
      by_contra! h
      have hlo := Nat.pow_le_pow_left h 2
      omega
    interval_cases z <;> omega
  · have hp := pow_pos hz 2
    omega
  · have hp := pow_pos hz 2
    omega

private theorem prefix_occurs_at_least_three {a : ℕ→ℕ} {n : ℕ}
    (hzero : a 0=3) (hprefix : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) : 3≤a n := by
  cases n with
  | zero => omega
  | succ i =>
    have hi : 0<a i := by
      cases i with
      | zero => omega
      | succ j => exact (hprefix j (by omega)).1.1
    have h := (hprefix i (by omega)).1
    obtain ⟨z,hz,hz₁|hz₂|hz₃⟩ := h.2.2
    · exact leg_at_least_three h.1 hi ((add_comm _ _).trans hz₁)
    · have hi3 := leg_at_least_three hi hz hz₂
      by_contra! hsmall
      have hu := Nat.pow_le_pow_left (show a (i+1)≤2 by omega) 2
      have hl := Nat.pow_le_pow_left hi3 2
      omega
    · exact leg_at_least_three h.1 hz hz₃

private theorem four_endpoint_extends {a : ℕ→ℕ} {n : ℕ}
    (hzero : a 0=3) (hprefix : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) (hfour : a n=4) : ∃ m : ℕ, 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m := by
  have hn : 0<n := by
    by_contra! h
    have : n=0 := by omega
    subst n
    omega
  have hp₄ : PythPair 3 4 := ⟨5,by decide,Or.inl (by decide)⟩
  have h4 : a 1=4 := by
    have h := hprefix 0 hn
    have hle : a 1≤4 := h.2 ⟨by decide, by simp [hzero], by simpa [hzero] using hp₄⟩
    have hge := prefix_occurs_at_least_three hzero (n := 1) (fun i hi => hprefix i (by omega))
    have hne : a 1≠3 := by
      intro heq
      have hpair : PythPair (a 0) (a 1) := h.1.2.2
      rw [hzero,heq] at hpair
      exact no_self_pair_at_three hpair
    omega
  have hindex : n=1 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    by_contra! ht
    have h := (hprefix i (Nat.lt_succ_self i)).1.2.1 1 (by omega)
    exact h (h4.trans hfour.symm)
  subst n
  refine ⟨5,by decide,?_,?_⟩
  · intro i hi
    interval_cases i <;> simp [hzero,h4]
  · rw [hfour]
    exact ⟨3,by decide,Or.inr (Or.inl (by decide))⟩

/-- A prefix starting at three can continue at the remaining negative Pell endpoints. -/
def H1 : Prop := ∀ (a : ℕ→ℕ) (n s w : ℕ), a 0 = 3 →
    (∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) →
    3 ≤ s → a n = 2 * s → s % 2 = 1 → w ^ 2 + 1 = 2 * s ^ 2 →
    ∃ m : ℕ, 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m

section

private theorem prefix_extends (h1 : H1) {a : ℕ→ℕ} {n : ℕ}
    (hzero : a 0=3) (hprefix : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧
      PythPair (a i) m} (a (i + 1))) : ∃ m : ℕ, 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m := by
  by_cases hfour : a n=4
  · exact four_endpoint_extends hzero hprefix hfour
  by_cases hnegative : ∃ s w : ℕ, a n=2*s ∧ s%2=1 ∧ w^2+1=2*s^2
  · obtain ⟨s,w,hs,ho,hw⟩ := hnegative
    have hsize := prefix_occurs_at_least_three hzero hprefix
    exact h1 a n s w hzero hprefix (by omega) hs ho hw
  · exact extends_outside_negative_pell hprefix (prefix_occurs_at_least_three hzero hprefix) hfour hnegative

private theorem infinite_greedy (h1 : H1) : ∃ a, IsA235598 a := by
  let step : (n : ℕ) → ((j : ℕ) → j < n → ℕ) → ℕ
    | 0, _ => 3
    | n + 1, previous =>
      sInf {m : ℕ | 0 < m ∧ (∀ j : Fin (n + 1), previous j j.isLt ≠ m) ∧
        PythPair (previous n (Nat.lt_succ_self n)) m}
  let greedy : ℕ → ℕ := fun n => Nat.strongRecOn n step
  have hzero : greedy 0 = 3 := by
    change Nat.strongRecOn 0 step = 3
    rw [Nat.strongRecOn_eq step 0]
  have hsucc (n : ℕ) : greedy (n + 1) = sInf {m : ℕ | 0 < m ∧
      (∀ j : Fin (n + 1), greedy j ≠ m) ∧ PythPair (greedy n) m} := by
    change (show ℕ from Nat.strongRecOn (n + 1) step) = _
    rw [Nat.strongRecOn_eq step (n + 1)]
  refine ⟨greedy, ?_⟩
  have hprefix (n : ℕ) : ∀ i < n, IsLeast {m : ℕ | 0 < m ∧ (∀ j ≤ i, greedy j ≠ m) ∧
      PythPair (greedy i) m} (greedy (i + 1)) := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | heq
      · exact ih i hil
      · subst i
        obtain ⟨x,hx,hnew,hpair⟩ := prefix_extends h1 hzero ih
        rw [hsucc]
        have hnon : {m : ℕ | 0 < m ∧ (∀ j : Fin (n+1), greedy j ≠ m) ∧
            PythPair (greedy n) m}.Nonempty := ⟨x,hx,fun j => hnew j (by omega),hpair⟩
        refine ⟨?_,?_⟩
        · obtain ⟨hpos,hfresh,hadj⟩ := Nat.sInf_mem hnon
          exact ⟨hpos,fun j hj => hfresh ⟨j,by omega⟩,hadj⟩
        · intro y hy
          exact Nat.sInf_le (s := {m : ℕ | 0 < m ∧ (∀ j : Fin (n+1), greedy j ≠ m) ∧
            PythPair (greedy n) m}) ⟨hy.1,fun j => hy.2.1 j (by omega),hy.2.2⟩
  exact ⟨hzero,fun n => hprefix (n+1) n (by omega)⟩

end

/-- Every even integer from four onward appears in an infinite greedy walk. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA235598 a → ∀ t : ℕ, 2 ≤ t → ∃ n, a n = 2 * t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236243.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := infinite_greedy h1
  refine ⟨a, ha, ?_⟩
  intro x hx
  by_cases he : x%2=0
  · simpa only [show 2*(x/2)=x by omega] using h2 a ha (x/2) (by omega)
  let t := x/2
  have ht : 1≤t := by dsimp [t]; omega
  have hxt : x=2*t+1 := by dsimp [t]; omega
  have hl := odd_canonical_least t ht false
  simp only [Bool.toNat_false,add_zero,←hxt] at hl
  have ht2 := Nat.pow_le_pow_left ht 2
  obtain ⟨i,hi⟩ := h2 a ha (t^2+t) (by omega)
  have hi' : a i=2*t^2+2*t := by rw [hi]; ring
  by_cases hseen : ∃ j : ℕ, j ≤ i ∧ a j = x
  · obtain ⟨j,_,hj⟩ := hseen
    exact ⟨j,hj⟩
  · have hstep := ha.2 i
    have hle : a (i+1)≤x := hstep.2
      ⟨by omega,fun j hj heq => hseen ⟨j,hj,heq⟩,by rw [hi']; exact hl.1.2⟩
    have hge : x≤a (i+1) := hl.2 ⟨hstep.1.1,by rw [←hi']; exact hstep.1.2.2⟩
    exact ⟨i+1,le_antisymm hle hge⟩

end OMA.R_oeis_a236243_R1
