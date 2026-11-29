import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H2 := by
  intro p R i hp
  induction R with
  | zero =>
      simp only [pow_zero, pow_one]
      refine Finset.card_le_one.mpr ?_
      intro c1 hc1 c2 hc2
      have hc1r := (Finset.mem_filter.mp hc1).1
      have hc2r := (Finset.mem_filter.mp hc2).1
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      have hmod1 : c1 % p = i := by
        simpa using h1
      have hmod2 : c2 % p = i := by
        simpa using h2
      have hc1p : c1 < p := Finset.mem_range.mp hc1r
      have hc2p : c2 < p := Finset.mem_range.mp hc2r
      rw [← Nat.mod_eq_of_lt hc1p, hmod1, ← hmod2, Nat.mod_eq_of_lt hc2p]
  | succ R ih =>
      let m := p ^ (R + 1)
      have hm0 : 0 < m := Nat.pow_pos (Nat.Prime.pos hp)
      have hp0 : 0 < p := Nat.Prime.pos hp
      let A := (Finset.range m).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p
      let B := (Finset.range p).filter fun b => 2 * b < p
      let C := (Finset.range (p ^ (R + 1 + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range (R + 1), 2 * ((c / p ^ (r + 1)) % p) < p
      have hA : A.card ≤ ((p + 1) / 2) ^ R := by
        simpa [A, m] using ih
      have hB : B.card = (p + 1) / 2 := by
        have hset : B = Finset.range ((p + 1) / 2) := by
          ext b
          simp only [B, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hbp, h2⟩
            omega
          · intro hb
            constructor
            · omega
            · omega
        simp [hset]
      have hC : C.card = A.card * B.card := by
        refine Finset.card_bij (fun c (_ : c ∈ C) => (c % m, c / m)) ?_ ?_ ?_
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          have hcr : c < p ^ (R + 1 + 1) := Finset.mem_range.mp hc'.1
          have hcond := hc'.2
          have hmodi : c % p = i := hcond.1
          have hall : ∀ r ∈ Finset.range (R + 1), 2 * ((c / p ^ (r + 1)) % p) < p := hcond.2
          have ha_lt : c % m < m := Nat.mod_lt _ hm0
          have hb_lt : c / m < p := by
            have : c < p * m := by simpa [m, Nat.pow_succ, Nat.mul_comm] using hcr
            exact Nat.div_lt_iff_lt_mul hm0 |>.mpr this
          have hdvd : p ∣ m := Nat.dvd_pow_self p (by omega)
          have hsplit : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
          have hmoda : (c % m) % p = c % p := by
            have hcm : c = c % m + m * (c / m) := (Nat.mod_add_div c m).symm
            calc
              (c % m) % p = (c % m + p * ((m / p) * (c / m))) % p := by
                rw [← Nat.add_mul_mod_self_left (c % m) p ((m / p) * (c / m))]
              _ = (c % m + m * (c / m)) % p := by rw [hsplit, Nat.mul_assoc]
              _ = c % p := by rw [← hcm]
          have ha_mod : (c % m) % p = i := by rw [hmoda, hmodi]
          have ha_digits : ∀ r ∈ Finset.range R, 2 * (((c % m) / p ^ (r + 1)) % p) < p := by
            intro r hr
            have hrR : r < R := Finset.mem_range.mp hr
            have hr1 : r + 1 ≤ R + 1 := by omega
            have hpow : p ^ (r + 1) ∣ m := Nat.pow_dvd_pow p hr1
            have hmdiv : m = p ^ (r + 1) * (m / p ^ (r + 1)) := (Nat.mul_div_cancel' hpow).symm
            have hpos : 0 < p ^ (r + 1) := Nat.pow_pos hp0
            have hdiv : c / p ^ (r + 1) = (c % m) / p ^ (r + 1) + (m / p ^ (r + 1)) * (c / m) := by
              have hcm : c = c % m + m * (c / m) := (Nat.mod_add_div c m).symm
              rw [hcm, hmdiv, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div hpos, Nat.add_comm]
            have hexp : 1 ≤ (R + 1) - (r + 1) := by omega
            have hpdvd : p ∣ m / p ^ (r + 1) := by
              rw [Nat.pow_div hr1 hp0]
              exact Nat.dvd_pow_self p (by omega : (R + 1) - (r + 1) ≠ 0)
            have hmodd' : (c / p ^ (r + 1)) % p = ((c % m) / p ^ (r + 1)) % p := by
              have ht : (m / p ^ (r + 1)) * (c / m) = p * ((m / p ^ (r + 1) / p) * (c / m)) := by
                have hmul : m / p ^ (r + 1) = p * ((m / p ^ (r + 1)) / p) :=
                  (Nat.mul_div_cancel' hpdvd).symm
                rw [hmul, Nat.mul_assoc]
              rw [hdiv, ht, Nat.add_mul_mod_self_left]
            have hlt := hall r (Finset.mem_range.mpr (by omega))
            simpa [hmodd'] using hlt
          have hb_small : 2 * (c / m) < p := by
            have hR : R ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
            have hlt := hall R hR
            have hbmod : (c / m) % p = c / m := Nat.mod_eq_of_lt hb_lt
            simpa [m, hbmod] using hlt
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ⟨ha_mod, ha_digits⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_small⟩⟩
        · intro c1 hc1 c2 hc2 heq
          have h1 : c1 = c1 % m + m * (c1 / m) := (Nat.mod_add_div c1 m).symm
          have h2 : c2 = c2 % m + m * (c2 / m) := (Nat.mod_add_div c2 m).symm
          rw [h1, h2]
          have hpair := Prod.ext_iff.mp heq
          rw [hpair.1, hpair.2]
        · intro b hb
          obtain ⟨ha, hbB⟩ := Finset.mem_product.mp hb
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hbB
          have ha_lt : b.1 < m := Finset.mem_range.mp ha'.1
          have hb_lt : b.2 < p := Finset.mem_range.mp hb'.1
          let c := b.1 + m * b.2
          have hc_lt : c < p ^ (R + 1 + 1) := by
            have : c < m * p := by
              calc
                c = b.1 + m * b.2 := rfl
                _ < m + m * b.2 := Nat.add_lt_add_right ha_lt _
                _ = m * (b.2 + 1) := by rw [Nat.mul_succ, Nat.add_comm]
                _ ≤ m * p := Nat.mul_le_mul_left _ hb_lt
            simpa [c, m, Nat.pow_succ, Nat.mul_comm] using this
          have hmod : c % p = i := by
            have hdvd : p ∣ m := Nat.dvd_pow_self p (by omega)
            have hsplit : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
            have ha_mod : b.1 % p = i := ha'.2.1
            calc
              c % p = (b.1 + m * b.2) % p := rfl
              _ = (b.1 + p * ((m / p) * b.2)) % p := by rw [hsplit, Nat.mul_assoc]
              _ = b.1 % p := Nat.add_mul_mod_self_left _ _ _
              _ = i := ha_mod
          have hdigits : ∀ r ∈ Finset.range (R + 1), 2 * ((c / p ^ (r + 1)) % p) < p := by
            intro r hr
            have hr' : r < R + 1 := Finset.mem_range.mp hr
            by_cases hrR : r < R
            · have hpos : 0 < p ^ (r + 1) := Nat.pow_pos hp0
              have hr1 : r + 1 ≤ R + 1 := by omega
              have hpow : p ^ (r + 1) ∣ m := Nat.pow_dvd_pow p hr1
              have hmdiv : m = p ^ (r + 1) * (m / p ^ (r + 1)) := (Nat.mul_div_cancel' hpow).symm
              have hdiv : c / p ^ (r + 1) =
                  b.1 / p ^ (r + 1) + (m / p ^ (r + 1)) * b.2 := by
                have hc : c = b.1 + m * b.2 := rfl
                rw [hc, hmdiv, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div hpos, Nat.add_comm]
              have hpdvd : p ∣ m / p ^ (r + 1) := by
                rw [Nat.pow_div hr1 hp0]
                exact Nat.dvd_pow_self p (by omega)
              have hmul : (m / p ^ (r + 1)) * b.2 = p * ((m / p ^ (r + 1) / p) * b.2) := by
                have hm' : m / p ^ (r + 1) = p * ((m / p ^ (r + 1)) / p) :=
                  (Nat.mul_div_cancel' hpdvd).symm
                rw [hm', Nat.mul_assoc]
              have hlt := ha'.2.2 r (Finset.mem_range.mpr hrR)
              simpa [hdiv, hmul, Nat.add_mul_mod_self_left] using hlt
            · have hrEq : r = R := by omega
              have hdiv : c / m = b.2 := by
                rw [show c = m * b.2 + b.1 by rw [c, Nat.add_comm], Nat.mul_add_div hm0, Nat.div_eq_of_lt ha_lt, Nat.add_zero]
              have hmodb : (c / p ^ (R + 1)) % p = b.2 := by
                simpa [m, hdiv, Nat.mod_eq_of_lt hb_lt] using rfl
              simpa [hrEq, hmodb] using hb'.2
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, ⟨hmod, hdigits⟩⟩, ?_⟩
          have hmodm : c % m = b.1 := by
            rw [show c = b.1 + m * b.2 by rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
          have hdivm : c / m = b.2 := by
            rw [show c = m * b.2 + b.1 by rw [Nat.add_comm], Nat.mul_add_div hm0, Nat.div_eq_of_lt ha_lt, Nat.add_zero]
          simp [hmodm, hdivm]
      have hpow : ((p + 1) / 2) ^ R * ((p + 1) / 2) = ((p + 1) / 2) ^ (R + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hle : C.card ≤ ((p + 1) / 2) ^ (R + 1) := by
        calc
          C.card = A.card * B.card := hC
          _ ≤ ((p + 1) / 2) ^ R * B.card := Nat.mul_le_mul_right _ hA
          _ = ((p + 1) / 2) ^ R * ((p + 1) / 2) := by rw [hB]
          _ = ((p + 1) / 2) ^ (R + 1) := hpow
      simpa [C, m] using hle

