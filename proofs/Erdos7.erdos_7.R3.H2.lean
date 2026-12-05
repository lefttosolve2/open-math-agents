import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

/-!
# Residue-swapping normalization for Erdos7.erdos_7.R3.H2

Given an odd square-free covering system `F` in which an odd prime `p` occurs as a modulus
exactly twice with distinct residues `r₀` and `r₁` modulo `p`, we construct an affine change of
variables `w ↦ a * (w - r₀)` with `a` coprime to every modulus in `F` and
`a * (r₁ - r₀) ≡ 1 (mod p)`. This produces a new double cover `F'` with identical moduli
containing `(p, 0)` and `(p, 1)`.
-/

namespace OMA.P_Erdos7_erdos_7_R3_H2

private lemma not_dvd_div_of_squarefree {p m : ℕ} (hp : p.Prime) (hsq : Squarefree m)
    (hd : p ∣ m) : ¬ p ∣ (m / p) := by
  intro ⟨k, hk⟩
  have hpp : p * p ∣ m := ⟨k, by
    have hm : p * (m / p) = m := Nat.mul_div_cancel' hd
    calc m = p * (m / p) := hm.symm
      _ = p * (p * k) := by rw [hk]
      _ = p * p * k := by ring⟩
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))

end OMA.P_Erdos7_erdos_7_R3_H2

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H2 := by
  classical
  unfold OMA.R_Erdos7_erdos_7_R3.H2
  dsimp only
  intro p F ⟨hp, hp3, hcov, hmod, hcard, hdiff, huniq⟩
  obtain ⟨c₀, c₁, hc01, hfilt⟩ := Finset.card_eq_two.mp hcard
  have hc₀_in : c₀ ∈ F.filter (fun c => c.1 = p) := by rw [hfilt]; simp
  have hc₁_in : c₁ ∈ F.filter (fun c => c.1 = p) := by rw [hfilt]; simp
  have hc₀F : c₀ ∈ F := (Finset.mem_filter.mp hc₀_in).1
  have hc₀p : c₀.1 = p := (Finset.mem_filter.mp hc₀_in).2
  have hc₁F : c₁ ∈ F := (Finset.mem_filter.mp hc₁_in).1
  have hc₁p : c₁.1 = p := (Finset.mem_filter.mp hc₁_in).2
  have hndvd : ¬ (p : ℤ) ∣ c₁.2 - c₀.2 := by
    intro h
    apply hdiff c₀ hc₀F c₁ hc₁F hc₀p hc₁p hc01
    have : c₀.2 - c₁.2 = -(c₁.2 - c₀.2) := by ring
    rw [this]
    exact dvd_neg.mpr h
  -- Product `Q` of p-free parts of moduli in `F`
  let strip : ℕ × ℤ → ℕ := fun c => if p ∣ c.1 then c.1 / p else c.1
  let Q : ℕ := ∏ c ∈ F, strip c
  have hpQ : Nat.Coprime p Q := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    rw [hp.prime.dvd_finset_prod_iff] at hd
    obtain ⟨c, hcF, hpc⟩ := hd
    dsimp only [strip] at hpc
    split_ifs at hpc with h
    · exact OMA.P_Erdos7_erdos_7_R3_H2.not_dvd_div_of_squarefree hp (hmod c hcF).2.2 h hpc
    · exact h hpc
  have hc_dvd : ∀ c ∈ F, c.1 ∣ p * Q := by
    intro c hcF
    have hst : strip c ∣ Q := Finset.dvd_prod_of_mem strip hcF
    dsimp only [strip] at hst
    split_ifs at hst with h
    · rw [← Nat.mul_div_cancel' h]
      exact Nat.mul_dvd_mul_left p hst
    · exact dvd_mul_of_dvd_right hst p
  -- Bezout coefficients for `p` and `c₁.2 - c₀.2`, and for `p` and `Q`
  have hcop_pd : IsCoprime (p : ℤ) (c₁.2 - c₀.2) :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
  obtain ⟨k, a₀, hbez⟩ := hcop_pd
  have hcop_pQ : IsCoprime (p : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hpQ
  have ⟨u, v, huv⟩ := hcop_pQ
  let d : ℤ := c₁.2 - c₀.2
  let a : ℤ := a₀ * (v * (Q : ℤ)) + u * (p : ℤ)
  let b : ℤ := d * (v * (Q : ℤ)) + u * (p : ℤ)
  have ha_p : (p : ℤ) ∣ a * d - 1 := by
    refine ⟨-k + (1 - a₀) * u * d, ?_⟩
    have h1 : v * (Q : ℤ) = 1 - u * (p : ℤ) := by linarith
    have h2 : a₀ * d = 1 - k * (p : ℤ) := by linarith [hbez]
    dsimp only [a, d] at *
    rw [h1]
    linear_combination h2
  have hab_p : (p : ℤ) ∣ a * b - 1 := by
    obtain ⟨t, ht⟩ := ha_p
    refine ⟨t + a * (1 - d) * u, ?_⟩
    have h1 : v * (Q : ℤ) = 1 - u * (p : ℤ) := by linarith
    dsimp only [b]
    rw [h1]
    linear_combination ht
  have hab_Q : (Q : ℤ) ∣ a * b - 1 := by
    refine ⟨((a₀ - 1) + (d - 1) + (a₀ - 1) * (d - 1) * (v * (Q : ℤ))) * v, ?_⟩
    have h1 : u * (p : ℤ) = 1 - v * (Q : ℤ) := by linarith
    dsimp only [a, b]
    rw [h1]
    ring
  have hab_pQ : ((p * Q : ℕ) : ℤ) ∣ a * b - 1 := by
    rw [Nat.cast_mul]
    exact hcop_pQ.mul_dvd hab_p hab_Q
  -- Define transformed family `F'`
  let f : ℕ × ℤ → ℕ × ℤ := fun c =>
    if c = c₀ then (p, (0 : ℤ))
    else if c = c₁ then (p, (1 : ℤ))
    else (c.1, a * (c.2 - c₀.2))
  let F' : Finset (ℕ × ℤ) := F.image f
  have hf_fst : ∀ c ∈ F, (f c).1 = c.1 := by
    intro c _
    dsimp only [f]
    split_ifs with h0 h1
    · rw [h0, hc₀p]
    · rw [h1, hc₁p]
    · rfl
  have hf_cong : ∀ c ∈ F, (c.1 : ℤ) ∣ (f c).2 - a * (c.2 - c₀.2) := by
    intro c _
    dsimp only [f]
    split_ifs with h0 h1
    · rw [h0]; simp
    · rw [h1, hc₁p]
      have : (1 : ℤ) - a * (c₁.2 - c₀.2) = -(a * d - 1) := by dsimp only [d]; ring
      rw [this]
      exact dvd_neg.mpr ha_p
    · simp
  have hmem0 : (p, (0 : ℤ)) ∈ F' := by
    refine Finset.mem_image.mpr ⟨c₀, hc₀F, ?_⟩
    simp [f]
  have hmem1 : (p, (1 : ℤ)) ∈ F' := by
    refine Finset.mem_image.mpr ⟨c₁, hc₁F, ?_⟩
    simp [f, Ne.symm hc01]
  have hfilt' : F'.filter (fun c => c.1 = p) = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, F', Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hcF, rfl⟩, hcp⟩
      rw [hf_fst c hcF] at hcp
      have hc_in : c ∈ F.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hcF, hcp⟩
      rw [hfilt] at hc_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      rcases hc_in with rfl | rfl
      · left; simp [f]
      · right; simp [f, Ne.symm hc01]
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image.mp hmem0, rfl⟩
      · exact ⟨Finset.mem_image.mp hmem1, rfl⟩
  refine ⟨F', ⟨hp, hp3, ?_, ?_, ?_, ?_, ?_⟩, hmem0, hmem1⟩
  · -- Covering
    intro w
    obtain ⟨c, hcF, hdiv⟩ := hcov (b * w + c₀.2)
    refine ⟨f c, Finset.mem_image_of_mem f hcF, ?_⟩
    rw [hf_fst c hcF]
    have h1 : (c.1 : ℤ) ∣ a * (b * w + c₀.2 - c.2) := dvd_mul_of_dvd_right hdiv a
    have h2 : (c.1 : ℤ) ∣ (a * b - 1) * w :=
      dvd_mul_of_dvd_left (dvd_trans (Int.ofNat_dvd.mpr (hc_dvd c hcF)) hab_pQ) w
    have h3 : (c.1 : ℤ) ∣ (f c).2 - a * (c.2 - c₀.2) := hf_cong c hcF
    have h4 : (c.1 : ℤ) ∣ a * (b * w + c₀.2 - c.2) - (a * b - 1) * w - ((f c).2 - a * (c.2 - c₀.2)) :=
      dvd_sub (dvd_sub h1 h2) h3
    convert h4 using 1
    ring
  · -- Moduli properties
    intro x hx
    obtain ⟨c, hcF, rfl⟩ := Finset.mem_image.mp hx
    rw [hf_fst c hcF]
    exact hmod c hcF
  · -- Exactly two classes with modulus `p`
    rw [hfilt']
    refine Finset.card_pair ?_
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  · -- Distinct residues mod `p`
    intro x hx y hy hxp hyp hxy
    have hx' : x ∈ F'.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hx, hxp⟩
    have hy' : y ∈ F'.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hy, hyp⟩
    rw [hfilt'] at hx' hy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hxy
    · intro h
      have h1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = -((0 : ℤ) - 1) := by norm_num
        rw [this]; exact dvd_neg.mpr h
      have h1' : p ∣ 1 := Int.ofNat_dvd.mp h1
      have := Nat.le_of_dvd one_pos h1'
      omega
    · intro h
      have h1' : p ∣ 1 := Int.ofNat_dvd.mp (by simpa using h)
      have := Nat.le_of_dvd one_pos h1'
      omega
    · exact absurd rfl hxy
  · -- Uniqueness for moduli ≠ p
    intro x hx y hy hxy hne
    obtain ⟨c, hcF, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, hdF, rfl⟩ := Finset.mem_image.mp hy
    rw [hf_fst c hcF, hf_fst d hdF] at hxy
    rw [hf_fst c hcF] at hne
    rw [huniq c hcF d hdF hxy hne]
