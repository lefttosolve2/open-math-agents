import OMAStatements.S_mo_392583
import Mathlib


namespace OMA.W202

theorem cop (x n m : ℕ) (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ x → p ∣ n → False) :
    ∃ k : ℕ, (x + k * n).Coprime m := by
  let ps : Finset ℕ := {p ∈ m.primeFactors | ¬p ∣ x}
  refine ⟨ps.prod id, ?_⟩
  apply Nat.coprime_of_dvd
  intro p pp hp hpn
  by_cases hpx : p ∣ x
  · have h2 := Nat.dvd_sub hp hpx
    rw [add_comm, Nat.add_sub_cancel] at h2
    rcases pp.dvd_mul.mp h2 with h3 | h3
    · have ⟨q, hq, hq'⟩ := (pp.prime.dvd_finsetProd_iff id).mp h3
      rw [Finset.mem_filter, Nat.mem_primeFactors,
        ← (Nat.prime_dvd_prime_iff_eq pp hq.1.1).mp hq'] at hq
      exact hq.2 hpx
    · exact h p pp hpn hpx h3
  · have pps : p ∈ ps := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, hpn, hm⟩, hpx⟩
    have h2 := Nat.dvd_sub hp ((Finset.dvd_prod_of_mem id pps).mul_right n)
    rw [Nat.add_sub_cancel] at h2
    exact hpx h2

end OMA.W202

theorem OMA.solution : type_of% @OMA.S_mo_392583.main := by
  intro N hN g
  have : NeZero N := ⟨hN.ne'⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  set c₀ : ℕ := if (g 1 0).val = 0 then N else (g 1 0).val with hc₀
  have hc₀pos : c₀ ≠ 0 := by
    rw [hc₀]; split_ifs with h
    · exact hN.ne'
    · exact h
  have hc₀g : (c₀ : ZMod N) = g 1 0 := by
    rw [hc₀]; split_ifs with h
    · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero _).mp h).symm
    · exact ZMod.natCast_zmod_val _
  set d₀ : ℕ := (g 1 1).val with hd₀
  have hd₀g : (d₀ : ZMod N) = g 1 1 := ZMod.natCast_zmod_val _
  obtain ⟨k, hk⟩ := OMA.W202.cop d₀ N c₀ hc₀pos (by
    intro p pp hpc hpd hpN
    have h1 := congrArg (ZMod.castHom hpN (ZMod p)) hdet
    rw [← hc₀g, ← hd₀g] at h1
    simp only [map_sub, map_mul, map_natCast, map_one] at h1
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpc, (ZMod.natCast_eq_zero_iff _ _).mpr hpd] at h1
    have : Fact p.Prime := ⟨pp⟩
    simp at h1)
  set c₁ : ℤ := (c₀ : ℤ) with hc₁
  set d₁ : ℤ := ((d₀ + k * N : ℕ) : ℤ) with hd₁
  have hg : (Int.gcd c₁ d₁ : ℤ) = c₁ * Int.gcdA c₁ d₁ + d₁ * Int.gcdB c₁ d₁ := Int.gcd_eq_gcd_ab _ _
  have h1 : Int.gcd c₁ d₁ = 1 := by
    rw [hc₁, hd₁, Int.gcd_natCast_natCast]; exact hk.symm
  rw [h1] at hg
  set A := Int.gcdA c₁ d₁
  set B := Int.gcdB c₁ d₁
  set a₀ : ℤ := ((g 0 0).val : ℤ)
  set b₀ : ℤ := ((g 0 1).val : ℤ)
  have ha₀ : (a₀ : ZMod N) = g 0 0 := by simp [a₀]
  have hb₀ : (b₀ : ZMod N) = g 0 1 := by simp [b₀]
  have hc₁g : (c₁ : ZMod N) = g 1 0 := by simp [c₁, hc₀g]
  have hd₁g : (d₁ : ZMod N) = g 1 1 := by simp [d₁, hd₀g]
  set β : ℤ := (a₀ - B) * A + (b₀ + A) * B
  have hγ : (!![B + β * c₁, -A + β * d₁; c₁, d₁] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination (-1 : ℤ) * hg
  obtain ⟨γ, hγ'⟩ : ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![B + β * c₁, -A + β * d₁; c₁, d₁] := ⟨⟨_, hγ⟩, rfl⟩
  refine ⟨γ, ?_⟩
  have e1 := hdet
  have e2 : (A : ZMod N) * g 1 0 + (B : ZMod N) * g 1 1 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) hg
    push_cast at this; rw [hc₁g, hd₁g] at this; linear_combination -this
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, hγ']
  fin_cases i <;> fin_cases j <;> simp [β] <;> push_cast <;> simp only [ha₀, hb₀, hc₁g, hd₁g]
  · linear_combination (g 0 0) * e2 - (B : ZMod N) * e1
  · linear_combination (g 0 1) * e2 + (A : ZMod N) * e1
