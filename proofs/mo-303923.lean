import OMAStatements.S_mo_303923

open OMA.S_mo_303923

namespace OMA.P_mo_303923

private lemma pow_mul_injective {R : Type} [CommRing R] {p : ℕ}
    (hp : Function.Injective (fun z : R => (p : R) * z)) :
    ∀ d : ℕ, Function.Injective (fun z : R => (p : R) ^ d * z)
  | 0 => by intro x y h; simpa using h
  | d + 1 => by
      intro x y h
      have h1 : (p : R) * ((p : R) ^ d * x) = (p : R) * ((p : R) ^ d * y) := by
        simpa [pow_succ', mul_assoc] using h
      exact pow_mul_injective hp d (hp h1)

private lemma isUnit_one_add_p_pow {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (1 + (p : ℤ_[p]) ^ k) := by
  by_contra hnu
  have h1 : ‖1 + (p : ℤ_[p]) ^ k‖ < 1 := PadicInt.not_isUnit_iff.mp hnu
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm_p : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ hp1
  have h2 : ‖-((p : ℤ_[p]) ^ k)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hnorm_p (by omega)
  have h3 : ‖(1 + (p : ℤ_[p]) ^ k) + -((p : ℤ_[p]) ^ k)‖ < 1 :=
    PadicInt.norm_lt_one_add h1 h2
  simp at h3

end OMA.P_mo_303923

theorem OMA.solution : type_of% @OMA.S_mo_303923.main := by
  intro p hp R _ ι β N hβ hSep hp_inj F G a hexp
  constructor
  · intro hFG
    rcases hβ with ⟨γ, hγ⟩
    have ha : ∀ (u : ℤ_[p]ˣ) (k : ℕ), a u k = 0 := by
      intro u k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        apply hSep (a u k)
        intro m
        let r : ℕ := m + k * N + 1
        have hr : 1 ≤ N + r := by omega
        let v : ℤ_[p]ˣ := (OMA.P_mo_303923.isUnit_one_add_p_pow (p := p) hr).unit
        have hv : (v : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (N + r) := rfl
        let x : R := γ * (p : R) ^ r
        have ht : ι (u : ℤ_[p]) * (1 + β * x) = ι ((u * v : ℤ_[p]ˣ) : ℤ_[p]) := by
          have hbx : β * x = (p : R) ^ (N + r) := by
            calc
              β * x = (β * γ) * (p : R) ^ r := by simp [x, mul_assoc]
              _ = (p : R) ^ N * (p : R) ^ r := by rw [← hγ]
              _ = (p : R) ^ (N + r) := by rw [← pow_add]
          rw [hbx, Units.val_mul, map_mul, hv, map_add, map_one, map_pow, map_natCast]
        have hFGt : F R (RingHom.id R) (ι (u : ℤ_[p]) * (1 + β * x)) =
            G R (RingHom.id R) (ι (u : ℤ_[p]) * (1 + β * x)) := by
          rw [ht]
          exact hFG (u * v)
        obtain ⟨L, hL⟩ := hexp R hSep (RingHom.id R) u x (r * (k + 1))
        let l : ℕ := max L (k + 1)
        have hsum_dvd : (p : R) ^ (r * (k + 1)) ∣ ∑ i ∈ Finset.range l, a u i * x ^ i := by
          have hLl := hL l (le_max_left L (k + 1))
          simp only [RingHom.id_apply, hFGt, sub_self, zero_sub, dvd_neg] at hLl
          exact hLl
        have hsplit : ∑ i ∈ Finset.range l, a u i * x ^ i =
            a u k * x ^ k + ∑ i ∈ Finset.Ico (k + 1) l, a u i * x ^ i := by
          rw [← Finset.sum_range_add_sum_Ico _ (le_max_right L (k + 1))]
          rw [Finset.sum_range_succ]
          have hzero : ∑ i ∈ Finset.range k, a u i * x ^ i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [ih i (Finset.mem_range.mp hi), zero_mul]
          rw [hzero, zero_add]
        have htail_dvd : (p : R) ^ (r * (k + 1)) ∣
            ∑ i ∈ Finset.Ico (k + 1) l, a u i * x ^ i := by
          apply Finset.dvd_sum
          intro i hi
          have hki : k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hle : r * (k + 1) ≤ r * i := Nat.mul_le_mul_left r hki
          have hdvd1 : (p : R) ^ (r * (k + 1)) ∣ (p : R) ^ (r * i) := pow_dvd_pow (p : R) hle
          have hxpow : x ^ i = γ ^ i * (p : R) ^ (r * i) := by
            rw [mul_pow, ← pow_mul]
          rw [hxpow]
          exact dvd_trans hdvd1 (by
            refine ⟨a u i * γ ^ i, ?_⟩
            ring)
        rw [hsplit] at hsum_dvd
        have hterm_dvd : (p : R) ^ (r * (k + 1)) ∣ a u k * x ^ k :=
          (dvd_add_left htail_dvd).mp hsum_dvd
        have hmul_dvd : (p : R) ^ (r * (k + 1)) ∣ β ^ k * (a u k * x ^ k) :=
          dvd_mul_of_dvd_right hterm_dvd (β ^ k)
        have hsimp : β ^ k * (a u k * x ^ k) = (p : R) ^ (k * N + r * k) * a u k := by
          have h1 : β ^ k * x ^ k = (p : R) ^ (k * N + r * k) := by
            calc
              β ^ k * x ^ k = (β * γ) ^ k * (p : R) ^ (r * k) := by
                simp only [x, mul_pow, ← pow_mul]
                ring
              _ = ((p : R) ^ N) ^ k * (p : R) ^ (r * k) := by rw [← hγ]
              _ = (p : R) ^ (N * k) * (p : R) ^ (r * k) := by rw [← pow_mul]
              _ = (p : R) ^ (k * N + r * k) := by rw [← pow_add, Nat.mul_comm N k]
          calc
            β ^ k * (a u k * x ^ k) = (β ^ k * x ^ k) * a u k := by ring
            _ = (p : R) ^ (k * N + r * k) * a u k := by rw [h1]
        rw [hsimp] at hmul_dvd
        have hpow_le : (k * N + r * k) + m ≤ r * (k + 1) := by
          dsimp only [r]
          ring_nf
          omega
        have hdvd2 : (p : R) ^ ((k * N + r * k) + m) ∣ (p : R) ^ (k * N + r * k) * a u k :=
          dvd_trans (pow_dvd_pow (p : R) hpow_le) hmul_dvd
        rcases hdvd2 with ⟨c, hc⟩
        have hc' : (p : R) ^ (k * N + r * k) * a u k =
            (p : R) ^ (k * N + r * k) * ((p : R) ^ m * c) := by
          rw [hc, pow_add, mul_assoc]
        have hcancel : a u k = (p : R) ^ m * c :=
          OMA.P_mo_303923.pow_mul_injective hp_inj (k * N + r * k) hc'
        exact ⟨c, hcancel⟩
    refine ⟨ha, ?_⟩
    intro S _ hS φ t ⟨u, x, ht⟩
    rw [ht]
    apply sub_eq_zero.mp
    apply hS
    intro m
    obtain ⟨L, hL⟩ := hexp S hS φ u x m
    have hLL := hL L (le_refl L)
    have hzero : ∑ i ∈ Finset.range L, φ (a u i) * x ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ha u i, map_zero, zero_mul]
    simpa [hzero] using hLL
  · rintro ⟨_, hS⟩ u
    have h0 := hS R hSep (RingHom.id R) (ι (u : ℤ_[p])) ⟨u, 0, by simp⟩
    exact h0
