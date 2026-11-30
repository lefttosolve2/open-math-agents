import OMAStatements.S_oeis_a365892
import Mathlib

open OMA.S_oeis_a365892

/-- The admissible indices are exactly `|z - 1| + 2 z²` for integers `z ≠ 1`. -/
theorem OMA.a365892_char (m : ℕ) :
    Admissible m ↔ ∃ z : ℤ, z ≠ 1 ∧ (m : ℤ) = |z - 1| + 2 * z ^ 2 := by
  constructor
  · rintro ⟨u, v, w, hu, hg, hm, x₁, x₂, hid, hsp, z, hz⟩
    have h0 := hid 0
    have h1 := hid 1
    have hvw : (v : ℝ) + w = 0 := by
      have e : (u : ℝ) * (1 - x₁) * (1 - x₂) = u + u * (x₁ * x₂ - (x₁ + x₂)) := by ring
      rw [hsp, sub_self, mul_zero, add_zero] at e
      linarith
    have hvw' : v + w = 0 := by exact_mod_cast hvw
    have hroot : (u : ℝ) * (z : ℝ) ^ 2 + v * z + w = 0 := by
      rw [hid z]
      rcases hz with h | h
      · rw [← h, sub_self, mul_zero, zero_mul]
      · rw [← h, sub_self, mul_zero]
    have hroot' : u * z ^ 2 = v * (1 - z) := by
      have : u * z ^ 2 + v * z + w = 0 := by exact_mod_cast hroot
      linear_combination this - hvw'
    have hw : w = -v := by linarith
    have hcop : IsCoprime u v := by
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      have hd : ((Int.gcd u v : ℕ) : ℤ) ∣ w := by
        rw [hw]
        exact dvd_neg.mpr (Int.gcd_dvd_right u v)
      have h2 : Int.gcd u v ∣ Int.gcd ((Int.gcd u v : ℕ) : ℤ) w := Int.dvd_gcd dvd_rfl hd
      rw [hg] at h2
      exact Nat.dvd_one.mp h2
    have hz1 : z ≠ 1 := by
      rintro rfl
      apply hu
      simpa using hroot'
    have d1 : u ∣ z - 1 := by
      have : u ∣ (1 - z) * v := ⟨z ^ 2, by rw [mul_comm (1 - z), ← hroot']⟩
      have := hcop.dvd_of_dvd_mul_right this
      have e : z - 1 = -(1 - z) := by ring
      rw [e]
      exact dvd_neg.mpr this
    have d2 : z - 1 ∣ u := by
      have hc : IsCoprime (z - 1) (z ^ 2) := by
        have : IsCoprime (z - 1) z := ⟨-1, 1, by ring⟩
        exact this.pow_right
      apply hc.dvd_of_dvd_mul_right
      exact ⟨-v, by rw [hroot']; ring⟩
    have hua : |u| = |z - 1| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_eq_of_dvd_dvd d1 d2]
    have hpos : 0 < |z - 1| := abs_pos.mpr (sub_ne_zero.mpr hz1)
    have hva : |v| = z ^ 2 := by
      have h := congrArg abs hroot'
      rw [abs_mul, abs_mul, hua, abs_sub_comm 1 z, abs_of_nonneg (sq_nonneg z)] at h
      have h2 : |z - 1| * (z ^ 2 - |v|) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hpos.ne'
      · linarith
    refine ⟨z, hz1, ?_⟩
    rw [← hm, hw, abs_neg, hua, hva]
    ring
  · rintro ⟨z, hz, hm⟩
    have hz' : (z : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hz)
    refine ⟨z - 1, -z ^ 2, z ^ 2, sub_ne_zero.mpr hz, ?_, ?_, (z : ℝ), (z : ℝ) / ((z : ℝ) - 1), ?_, ?_,
      z, Or.inl rfl⟩
    · have hc : IsCoprime (z - 1) (-z ^ 2) := by
        have : IsCoprime (z - 1) z := ⟨-1, 1, by ring⟩
        exact this.pow_right.neg_right
      rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
      simp
    · rw [hm, abs_neg, abs_of_nonneg (sq_nonneg z)]
      ring
    · intro t
      push_cast
      field_simp
      ring
    · field_simp
      ring

/-- The increasing enumeration of the admissible indices (0-indexed). -/
def OMA.a365892_g (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k % 2 = 1 then 2 * (k / 2) ^ 2 + 5 * (k / 2) + 4
  else 2 * (k / 2 - 1) ^ 2 + 9 * (k / 2 - 1) + 9

theorem OMA.a365892_godd (t : ℕ) : OMA.a365892_g (2 * t + 1) = 2 * t ^ 2 + 5 * t + 4 := by
  unfold OMA.a365892_g
  rw [if_neg (by omega), if_pos (by omega), show (2 * t + 1) / 2 = t from by omega]

theorem OMA.a365892_geven (t : ℕ) : OMA.a365892_g (2 * t + 2) = 2 * t ^ 2 + 9 * t + 9 := by
  unfold OMA.a365892_g
  rw [if_neg (by omega), if_neg (by omega), show (2 * t + 2) / 2 - 1 = t from by omega]

theorem OMA.a365892_mono : StrictMono OMA.a365892_g := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show (0 + 1 : ℕ) = 2 * 0 + 1 from rfl, OMA.a365892_godd]
    decide
  obtain ⟨t, rfl | rfl⟩ : ∃ t, k = 2 * t + 1 ∨ k = 2 * t + 2 :=
    ⟨(k - 1) / 2, by omega⟩
  · rw [OMA.a365892_godd, show 2 * t + 1 + 1 = 2 * t + 2 from by ring, OMA.a365892_geven]
    nlinarith
  · rw [OMA.a365892_geven, show 2 * t + 2 + 1 = 2 * (t + 1) + 1 from by ring, OMA.a365892_godd]
    nlinarith

theorem OMA.a365892_range (m : ℕ) : Admissible m ↔ m ∈ Set.range OMA.a365892_g := by
  rw [OMA.a365892_char]
  constructor
  · rintro ⟨z, hz, hm⟩
    rcases lt_trichotomy z 1 with h | h | h
    · rcases eq_or_lt_of_le (show z ≤ 0 by omega) with h0 | h0
      · subst h0
        refine ⟨0, ?_⟩
        have : (m : ℤ) = 1 := by simpa using hm
        rw [show OMA.a365892_g 0 = 1 from rfl]
        omega
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = -((t : ℤ) + 1) := ⟨(-z - 1).toNat, by omega⟩
        refine ⟨2 * t + 1, ?_⟩
        rw [OMA.a365892_godd]
        have e : |-((t : ℤ) + 1) - 1| = (t : ℤ) + 2 := by
          rw [show -((t : ℤ) + 1) - 1 = -((t : ℤ) + 2) from by ring, abs_neg]
          exact abs_of_nonneg (by positivity)
        rw [e] at hm
        have : (m : ℤ) = ((2 * t ^ 2 + 5 * t + 4 : ℕ) : ℤ) := by
          rw [hm]
          push_cast
          ring
        exact_mod_cast this.symm
    · exact absurd h hz
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = (t : ℤ) + 2 := ⟨(z - 2).toNat, by omega⟩
      refine ⟨2 * t + 2, ?_⟩
      rw [OMA.a365892_geven]
      have e : |(t : ℤ) + 2 - 1| = (t : ℤ) + 1 := by
        rw [show (t : ℤ) + 2 - 1 = (t : ℤ) + 1 from by ring]
        exact abs_of_nonneg (by positivity)
      rw [e] at hm
      have : (m : ℤ) = ((2 * t ^ 2 + 9 * t + 9 : ℕ) : ℤ) := by
        rw [hm]
        push_cast
        ring
      exact_mod_cast this.symm
  · rintro ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, by norm_num, by simp [OMA.a365892_g]⟩
    obtain ⟨t, rfl | rfl⟩ : ∃ t, k = 2 * t + 1 ∨ k = 2 * t + 2 :=
      ⟨(k - 1) / 2, by omega⟩
    · refine ⟨-((t : ℤ) + 1), by omega, ?_⟩
      rw [OMA.a365892_godd, show -((t : ℤ) + 1) - 1 = -((t : ℤ) + 2) from by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      push_cast
      ring
    · refine ⟨(t : ℤ) + 2, by omega, ?_⟩
      rw [OMA.a365892_geven, show (t : ℤ) + 2 - 1 = (t : ℤ) + 1 from by ring,
        abs_of_nonneg (by positivity)]
      push_cast
      ring

theorem OMA.a365892_nth (k : ℕ) : Nat.nth Admissible k = OMA.a365892_g k := by
  have hinf : (Set.ofPred Admissible).Infinite := by
    have : Set.range OMA.a365892_g ⊆ Set.ofPred Admissible := by
      rintro _ ⟨i, rfl⟩
      exact (OMA.a365892_range _).mpr ⟨i, rfl⟩
    exact Set.Infinite.mono this (Set.infinite_range_of_injective OMA.a365892_mono.injective)
  have hS : ∀ n : ℕ, n ∈ {n : ℕ | ∀ hf : Set.Finite (Set.ofPred Admissible), n < hf.toFinset.card} :=
    fun n hf => absurd hf hinf
  have := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := Admissible) OMA.a365892_g
    (fun m hm => by
      obtain ⟨i, rfl⟩ := (OMA.a365892_range m).mp hm
      exact ⟨i, hS i, rfl⟩)
    (fun i _ => (OMA.a365892_range _).mpr ⟨i, rfl⟩)
    (OMA.a365892_mono.strictMonoOn _) (hS k)
  exact this.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a365892.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · show Nat.nth Admissible (1 - 1) = 1
    rw [OMA.a365892_nth]
    rfl
  · show ((Nat.nth Admissible (n - 1) : ℕ) : ℤ) = _
    rw [OMA.a365892_nth]
    obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 2 ∨ n = 2 * t + 3 := ⟨(n - 2) / 2, by omega⟩
    · rw [show 2 * t + 2 - 1 = 2 * t + 1 from by omega, OMA.a365892_godd]
      have hs : ((-1 : ℤ)) ^ (2 * t + 2) = 1 := Even.neg_one_pow ⟨t + 1, by ring⟩
      rw [hs]
      push_cast
      symm
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      ring
    · rw [show 2 * t + 3 - 1 = 2 * t + 2 from by omega, OMA.a365892_geven]
      have hs : ((-1 : ℤ)) ^ (2 * t + 3) = -1 := Odd.neg_one_pow ⟨t + 1, by ring⟩
      rw [hs]
      push_cast
      symm
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      ring
