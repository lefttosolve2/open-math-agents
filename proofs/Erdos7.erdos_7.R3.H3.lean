import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

/-!
# CRT extraction of fiber coverings for Erdos7.erdos_7.R3.H3

From a normalized square-free odd double cover `F` containing `(p, 0)` and `(p, 1)`,
we split the remaining classes into:
- `B`: classes with modulus not divisible by `p`, and
- `L ξ`: classes with modulus `p * m` (`m > 1`, `p ∤ m`) and residue `≡ ξ (mod p)`,
  recorded with reduced modulus `m`.

For every `ξ : Fin p` with `2 ≤ ξ.val` and every `z : ℤ`, CRT produces `w ≡ ξ (mod p)`
and `w ≡ z (mod M)` (where `M` is the product of all `p`-free parts), showing that
`B ∪ L ξ` covers `ℤ`.
-/

namespace OMA.P_Erdos7_erdos_7_R3_H3

private lemma not_dvd_div_of_squarefree {p m : ℕ} (hp : p.Prime) (hsq : Squarefree m)
    (hd : p ∣ m) : ¬ p ∣ (m / p) := by
  intro ⟨k, hk⟩
  have hpp : p * p ∣ m := ⟨k, by
    have hm : p * (m / p) = m := Nat.mul_div_cancel' hd
    calc m = p * (m / p) := hm.symm
      _ = p * (p * k) := by rw [hk]
      _ = p * p * k := by ring⟩
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))

end OMA.P_Erdos7_erdos_7_R3_H3

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H3 := by
  classical
  unfold OMA.R_Erdos7_erdos_7_R3.H3
  dsimp only
  intro p F ⟨⟨hp, hp3, hcov, hmod, hcard, hdiff, huniq⟩, hmem0, hmem1⟩
  have hpair_ne : (p, (0 : ℤ)) ≠ (p, (1 : ℤ)) := by
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  have hfilt : F.filter (fun c => c.1 = p) = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hmem0, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hmem1, rfl⟩
    · rw [hcard, Finset.card_pair hpair_ne]
  let B : Finset (ℕ × ℤ) := F.filter (fun c => ¬ p ∣ c.1)
  let L : Fin p → Finset (ℕ × ℤ) := fun ξ =>
    (F.filter (fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ c.2 % (p : ℤ) = (ξ.val : ℤ))).image
      (fun c => (c.1 / p, c.2))
  let strip : ℕ × ℤ → ℕ := fun c => if p ∣ c.1 then c.1 / p else c.1
  let M : ℕ := ∏ c ∈ F, strip c
  have hpM : Nat.Coprime p M := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    rw [hp.prime.dvd_finset_prod_iff] at hd
    obtain ⟨c, hcF, hpc⟩ := hd
    dsimp only [strip] at hpc
    split_ifs at hpc with h
    · exact OMA.P_Erdos7_erdos_7_R3_H3.not_dvd_div_of_squarefree hp (hmod c hcF).2.2 h hpc
    · exact h hpc
  have hcop_pM : IsCoprime (p : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hpM
  obtain ⟨u, v, huv⟩ := hcop_pM
  refine ⟨B, L, hp, hp3, ?_, ?_, ?_, ?_, ?_⟩
  · -- Properties of `B`
    intro c hcB
    obtain ⟨hcF, hnd⟩ := Finset.mem_filter.mp hcB
    exact ⟨(hmod c hcF).1, (hmod c hcF).2.1, hnd⟩
  · -- Properties of `L ξ`
    intro ξ c hcL
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcL
    obtain ⟨hdF, hpd, hdne, _⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdodd, hdsq⟩ := hmod d hdF
    have hdmul : p * (d.1 / p) = d.1 := Nat.mul_div_cancel' hpd
    refine ⟨?_, ?_, OMA.P_Erdos7_erdos_7_R3_H3.not_dvd_div_of_squarefree hp hdsq hpd⟩
    · by_contra hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : d.1 / p ≤ 1) with hq | hq
      · rw [hq, mul_zero] at hdmul; omega
      · rw [hq, mul_one] at hdmul; exact hdne hdmul.symm
    · rw [← hdmul] at hdodd
      exact (Nat.odd_mul.mp hdodd).2
  · -- Fiber covering for `2 ≤ ξ.val`
    intro ξ hξ2 z
    let w : ℤ := (ξ.val : ℤ) * (v * (M : ℤ)) + z * (u * (p : ℤ))
    have hw_p : (p : ℤ) ∣ w - (ξ.val : ℤ) := by
      refine ⟨(z - (ξ.val : ℤ)) * u, ?_⟩
      have h1 : v * (M : ℤ) = 1 - u * (p : ℤ) := by linarith
      dsimp only [w]
      rw [h1]
      ring
    have hw_M : (M : ℤ) ∣ w - z := by
      refine ⟨((ξ.val : ℤ) - z) * v, ?_⟩
      have h1 : u * (p : ℤ) = 1 - v * (M : ℤ) := by linarith
      dsimp only [w]
      rw [h1]
      ring
    obtain ⟨c, hcF, hcdiv⟩ := hcov w
    by_cases hcp : c.1 = p
    · have hc_in : c ∈ F.filter (fun x => x.1 = p) := Finset.mem_filter.mpr ⟨hcF, hcp⟩
      rw [hfilt] at hc_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      exfalso
      rcases hc_in with rfl | rfl
      · have hpd : (p : ℤ) ∣ (ξ.val : ℤ) := by
          have hsub := dvd_sub hcdiv hw_p
          simpa using hsub
        have hpd' : p ∣ ξ.val := Int.ofNat_dvd.mp hpd
        have hle := Nat.le_of_dvd (by omega) hpd'
        exact absurd hle (not_le_of_gt ξ.isLt)
      · have hpd : (p : ℤ) ∣ ((ξ.val - 1 : ℕ) : ℤ) := by
          have h1 : (p : ℤ) ∣ w - 1 := hcdiv
          have hsub := dvd_sub h1 hw_p
          have hcast : ((ξ.val - 1 : ℕ) : ℤ) = (w - 1) - (w - (ξ.val : ℤ)) := by omega
          rw [hcast]
          exact hsub
        have hpd' : p ∣ ξ.val - 1 := Int.ofNat_dvd.mp hpd
        have hle := Nat.le_of_dvd (by omega) hpd'
        have := ξ.isLt
        omega
    · by_cases hpd : p ∣ c.1
      · right
        have hpc2 : (p : ℤ) ∣ c.2 - (ξ.val : ℤ) := by
          have h1 : (p : ℤ) ∣ w - c.2 := dvd_trans (Int.ofNat_dvd.mpr hpd) hcdiv
          have heq : c.2 - (ξ.val : ℤ) = (w - (ξ.val : ℤ)) - (w - c.2) := by ring
          rw [heq]
          exact dvd_sub hw_p h1
        have hmod_eq : c.2 % (p : ℤ) = (ξ.val : ℤ) := by
          obtain ⟨t, ht⟩ := hpc2
          have hc2 : c.2 = (ξ.val : ℤ) + (p : ℤ) * t := by linarith
          rw [hc2, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ξ.isLt)
        refine ⟨(c.1 / p, c.2), Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hpd, hcp, hmod_eq⟩, rfl⟩, ?_⟩
        have hst : c.1 / p ∣ M := by
          have := Finset.dvd_prod_of_mem strip hcF
          simpa [strip, hpd] using this
        have h1 : ((c.1 / p : ℕ) : ℤ) ∣ w - c.2 :=
          dvd_trans (Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd hpd)) hcdiv
        have h2 : ((c.1 / p : ℕ) : ℤ) ∣ w - z :=
          dvd_trans (Int.ofNat_dvd.mpr hst) hw_M
        have heq : z - c.2 = (w - c.2) - (w - z) := by ring
        rw [heq]
        exact dvd_sub h1 h2
      · left
        refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hpd⟩, ?_⟩
        have hst : c.1 ∣ M := by
          have := Finset.dvd_prod_of_mem strip hcF
          simpa [strip, hpd] using this
        have h2 : (c.1 : ℤ) ∣ w - z := dvd_trans (Int.ofNat_dvd.mpr hst) hw_M
        have heq : z - c.2 = (w - c.2) - (w - z) := by ring
        rw [heq]
        exact dvd_sub hcdiv h2
  · -- Distinct moduli in `B`
    intro c hcB d hdB hcd
    obtain ⟨hcF, hnd⟩ := Finset.mem_filter.mp hcB
    obtain ⟨hdF, _⟩ := Finset.mem_filter.mp hdB
    have hne : c.1 ≠ p := fun h => hnd (h ▸ dvd_refl p)
    exact huniq c hcF d hdF hcd hne
  · -- Distinct reduced moduli across all `L ξ`
    intro ξ η c hcL d hdL hcd
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcL
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hdL
    obtain ⟨hc₀F, hpc₀, hc₀ne, hmodc₀⟩ := Finset.mem_filter.mp hc₀
    obtain ⟨hd₀F, hpd₀, hd₀ne, hmodd₀⟩ := Finset.mem_filter.mp hd₀
    dsimp only at hcd
    have heq_fst : c₀.1 = d₀.1 := by
      calc c₀.1 = p * (c₀.1 / p) := (Nat.mul_div_cancel' hpc₀).symm
        _ = p * (d₀.1 / p) := by rw [hcd]
        _ = d₀.1 := Nat.mul_div_cancel' hpd₀
    have heq0 : c₀ = d₀ := huniq c₀ hc₀F d₀ hd₀F heq_fst hc₀ne
    subst heq0
    refine ⟨Fin.ext ?_, rfl⟩
    have : (ξ.val : ℤ) = (η.val : ℤ) := by rw [← hmodc₀, hmodd₀]
    exact Int.ofNat.inj this
