/-
AI-assisted (Claude). Credit @timlantin.

Truncated p-adic valuation on ZMod (p ^ M): value at zero, unit layers,
agreement with the capped integer valuation, and minimality over lifts.

Everything is reduced to one transfer fact: for a lift y of x and k ≤ M,
p ^ k divides x.val iff p ^ k divides y.
-/
import OMAStatements.S_mo_293337

namespace OMA.P293337

open OMA.S_mo_293337

theorem key (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M)) (y : ℤ)
    (h : (y : ZMod (p ^ M)) = x) (k : ℕ) (hk : k ≤ M) :
    p ^ k ∣ x.val ↔ (p : ℤ) ^ k ∣ y := by
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  subst h
  have hv : (((y : ZMod (p ^ M)).val : ℕ) : ℤ) = y % ((p ^ M : ℕ) : ℤ) := ZMod.val_intCast y
  have hd : (p : ℤ) ^ k ∣ ((p ^ M : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ hk
  have h1 : p ^ k ∣ (y : ZMod (p ^ M)).val ↔
      ((p ^ k : ℕ) : ℤ) ∣ (((y : ZMod (p ^ M)).val : ℕ) : ℤ) := Int.natCast_dvd_natCast.symm
  rw [h1, hv, Nat.cast_pow, Int.emod_def]
  constructor
  · intro h2
    have := dvd_add h2 (hd.mul_right (y / ((p ^ M : ℕ) : ℤ)))
    rwa [sub_add_cancel] at this
  · intro h2
    exact dvd_sub h2 (hd.mul_right _)

theorem fg_char (p M : ℕ) (x : ZMod (p ^ M)) (t : ℕ) (ht : t ≤ M) :
    Nat.findGreatest (fun k => p ^ k ∣ x.val) M = t ↔
      p ^ t ∣ x.val ∧ (t < M → ¬ p ^ (t + 1) ∣ x.val) := by
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, fun h => h2 (Nat.lt_succ_self t) h⟩
    by_cases h0 : t = 0
    · subst h0
      simp
    · exact h1 h0
  · rintro ⟨h1, h2⟩
    refine ⟨ht, fun _ => h1, ?_⟩
    intro n hn hnM hd
    exact h2 (lt_of_lt_of_le hn hnM) (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hn)) hd)

theorem tv_int (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M)) (y : ℤ)
    (h : (y : ZMod (p ^ M)) = x) (t : ℕ) (ht : t ≤ M) :
    (truncatedPadicVal p M x).val = t ↔
      (p : ℤ) ^ t ∣ y ∧ (t < M → ¬ (p : ℤ) ^ (t + 1) ∣ y) := by
  show Nat.findGreatest (fun k => p ^ k ∣ x.val) M = t ↔ _
  rw [fg_char p M x t ht, key p M hp x y h t ht]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, fun hlt hd => b hlt ((key p M hp x y h (t + 1) hlt).mpr hd)⟩
  · rintro ⟨a, b⟩
    exact ⟨a, fun hlt hd => b hlt ((key p M hp x y h (t + 1) hlt).mp hd)⟩

theorem tv_le (p M : ℕ) (x : ZMod (p ^ M)) : (truncatedPadicVal p M x).val ≤ M :=
  Nat.lt_succ_iff.mp (truncatedPadicVal p M x).isLt

theorem tv_emult (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M)) (y : ℤ)
    (h : (y : ZMod (p ^ M)) = x) :
    ((truncatedPadicVal p M x).val : ℕ∞) = min (M : ℕ∞) (emultiplicity (p : ℤ) y) := by
  have hle := tv_le p M x
  obtain ⟨h1, h2⟩ := (tv_int p M hp x y h _ hle).mp rfl
  rcases hle.lt_or_eq with hlt | heq
  · have he : emultiplicity (p : ℤ) y = ((truncatedPadicVal p M x).val : ℕ) :=
      emultiplicity_eq_coe.mpr ⟨h1, h2 hlt⟩
    rw [he]
    exact (min_eq_right (by exact_mod_cast hle)).symm
  · have he : (M : ℕ∞) ≤ emultiplicity (p : ℤ) y := by
      rw [heq] at h1
      exact le_emultiplicity_of_pow_dvd h1
    rw [min_eq_left he, heq]

theorem eq_zero_of_top (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M))
    (heq : (truncatedPadicVal p M x).val = M) : x = 0 := by
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  have hd : p ^ M ∣ x.val := ((fg_char p M x M le_rfl).mp heq).1
  have hlt : x.val < p ^ M := ZMod.val_lt x
  have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  exact (ZMod.val_eq_zero x).mp h0

theorem lift_val (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M)) :
    (((x.val : ℕ) : ℤ) : ZMod (p ^ M)) = x := by
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val x

theorem attained (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M)) :
    ∃ y : ℤ, (y : ZMod (p ^ M)) = x ∧
      emultiplicity (p : ℤ) y = ((truncatedPadicVal p M x).val : ℕ∞) := by
  have hle := tv_le p M x
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨((x.val : ℕ) : ℤ), lift_val p M hp x, ?_⟩
    obtain ⟨h1, h2⟩ := (tv_int p M hp x _ (lift_val p M hp x) _ hle).mp rfl
    exact emultiplicity_eq_coe.mpr ⟨h1, h2 hlt⟩
  · have hx0 := eq_zero_of_top p M hp x heq
    refine ⟨((p ^ M : ℕ) : ℤ), ?_, ?_⟩
    · rw [hx0, Int.cast_natCast]
      exact ZMod.natCast_self _
    · rw [heq]
      refine emultiplicity_eq_coe.mpr ⟨?_, ?_⟩
      · rw [Nat.cast_pow]
      · intro hd
        have h3 : p ^ (M + 1) ∣ p ^ M := by exact_mod_cast hd
        have h4 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h3
        omega

theorem layers (p M : ℕ) (hp : p.Prime) (x : ZMod (p ^ M)) (m : Fin (M + 1)) :
    truncatedPadicVal p M x = m ↔
      ∃ u : (ZMod (p ^ M))ˣ, x = (p : ZMod (p ^ M)) ^ m.val * ↑u := by
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  have hm : m.val ≤ M := Nat.lt_succ_iff.mp m.isLt
  rw [Fin.ext_iff]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (fg_char p M x m.val hm).mp h
    rcases hm.lt_or_eq with hlt | heq
    · obtain ⟨w, hw⟩ := h1
      have hpw : ¬ p ∣ w := by
        rintro ⟨c, hc⟩
        exact h2 hlt ⟨c, by rw [hw, hc, pow_succ, mul_assoc]⟩
      have hcop : Nat.Coprime w (p ^ M) :=
        Nat.Coprime.pow_right M ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpw).symm
      refine ⟨ZMod.unitOfCoprime w hcop, ?_⟩
      rw [ZMod.coe_unitOfCoprime]
      calc x = ((x.val : ℕ) : ZMod (p ^ M)) := (ZMod.natCast_zmod_val x).symm
        _ = ((p ^ m.val * w : ℕ) : ZMod (p ^ M)) := by rw [hw]
        _ = (p : ZMod (p ^ M)) ^ m.val * (w : ZMod (p ^ M)) := by
          rw [Nat.cast_mul, Nat.cast_pow]
    · have hx0 := eq_zero_of_top p M hp x (h.trans heq)
      have hz : (p : ZMod (p ^ M)) ^ M = 0 := by
        have h5 := ZMod.natCast_self (p ^ M)
        rwa [Nat.cast_pow] at h5
      refine ⟨1, ?_⟩
      rw [hx0, heq, hz, zero_mul]
  · rintro ⟨u, hu⟩
    have hy : ((((p ^ m.val * (u : ZMod (p ^ M)).val : ℕ)) : ℤ) : ZMod (p ^ M)) = x := by
      rw [hu, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    refine (tv_int p M hp x _ hy m.val hm).mpr ⟨?_, ?_⟩
    · refine ⟨(((u : ZMod (p ^ M)).val : ℕ) : ℤ), ?_⟩
      rw [Nat.cast_mul, Nat.cast_pow]
    · intro hlt hd
      have hd2 : p ^ (m.val + 1) ∣ p ^ m.val * (u : ZMod (p ^ M)).val := by
        exact_mod_cast hd
      rw [pow_succ] at hd2
      have hpu : p ∣ (u : ZMod (p ^ M)).val :=
        Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd2
      have hcop : Nat.gcd (u : ZMod (p ^ M)).val (p ^ M) = 1 := ZMod.val_coe_unit_coprime u
      have hpM : p ∣ p ^ M := dvd_pow_self p (by omega)
      have h6 := Nat.dvd_gcd hpu hpM
      rw [hcop] at h6
      exact hp.one_lt.ne' (Nat.dvd_one.mp h6)

end OMA.P293337

theorem OMA.solution : type_of% @OMA.S_mo_293337.main := by
  intro p M hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (OMA.P293337.fg_char p M 0 M le_rfl).mpr
      ⟨by simp, fun h => absurd h (lt_irrefl _)⟩
  · exact OMA.P293337.layers p M hp
  · intro y
    exact OMA.P293337.tv_emult p M hp _ y rfl
  · intro x
    constructor
    · obtain ⟨y, hy, he⟩ := OMA.P293337.attained p M hp x
      exact ⟨y, hy, he⟩
    · rintro v ⟨y, hy, rfl⟩
      rw [OMA.P293337.tv_emult p M hp x y hy]
      exact min_le_right _ _
