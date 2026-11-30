import OMAStatements.S_oeis_a091529

/-!
# Nonzero harmonic factorial residues have natural density zero

Question: Leroy Quet, OEIS A091529 and A091528 (2004), https://oeis.org/A091529.
Formalization and proof: AndrewG179, with AI assistance. For n+1 ≥ 54, each summand
vanishes modulo n+1 unless n+1 is prime or twice prime. Chebyshev estimates
for the prime-counting function then bound the density.
-/

namespace A091529Factor
private theorem powfac (d t : ℕ) (hd : 0 < d) : d^t ∣ (d*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hg : d*t < d*(t+1) := by rw [Nat.mul_succ]; omega
    have hv := Nat.factorial_dvd_factorial (show d*t ≤ d*(t+1)-1 by omega)
    have hw : d ∣ d*(t+1) := dvd_mul_right ..
    have hz := Nat.mul_dvd_mul hw (ih.trans hv)
    have he : (d*(t+1)-1)+1 = d*(t+1) := by omega
    have hz' : d*d^t ∣ (d*(t+1)-1+1) * (d*(t+1)-1).factorial := by rw [he]; exact hz
    rw [← Nat.factorial_succ, he] at hz'
    simpa [pow_succ, Nat.mul_comm] using hz'
private theorem fac_div (d k : ℕ) (hd : 0 < d) : d^(k/d) ∣ k.factorial :=
  (powfac d _ hd).trans (Nat.factorial_dvd_factorial (by simpa [Nat.mul_comm] using Nat.div_mul_le_self k d))
private theorem remove_one (k j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
    (j-1).factorial * (k-j).factorial ∣ k.factorial / j := by
  obtain ⟨hj1,hjk⟩ := Finset.mem_Icc.mp hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have h := Nat.factorial_mul_factorial_dvd_factorial hjk
  rw [Nat.factorial_succ] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨c, ?_⟩
  simp only [Nat.succ_sub_one]
  rw [hc]
  simp [Nat.mul_assoc]
private theorem split_fac (n k j d b : ℕ) (hj : j ∈ Finset.Icc 1 k) (hk : k ≤ n)
    (hd : 0 < d) (hmd : d ∣ n+1) (hb : (b+2)*d ≤ n+1) :
    d^b ∣ (k.factorial / j) * (n-k).factorial := by
  let x := j-1
  let y := k-j
  let z := n-k
  have hxyz : x+y+z+2=n+1 := by have := Finset.mem_Icc.mp hj; dsimp [x,y,z]; omega
  have hsum : b ≤ x/d+y/d+z/d := by
    have hx := Nat.mod_add_div x d
    have hy := Nat.mod_add_div y d
    have hz := Nat.mod_add_div z d
    have h1 := Nat.mod_lt x hd
    have h2 := Nat.mod_lt y hd
    have h3 := Nat.mod_lt z hd
    by_contra! hh
    have h4 := Nat.mul_le_mul_left d (show (x/d+y/d+z/d)+1 ≤ b by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h4
    rw [Nat.add_mul,Nat.mul_comm b d] at hb
    omega
  refine (pow_dvd_pow d hsum).trans ?_
  rw [pow_add,pow_add]
  refine (Nat.mul_dvd_mul (Nat.mul_dvd_mul (fac_div d x hd) (fac_div d y hd)) (fac_div d z hd)).trans ?_
  exact Nat.mul_dvd_mul (remove_one k j hj) (dvd_refl _) 
private theorem bigpow (p r : ℕ) (hp : 2 ≤ p) : (r+6)*p ≤ p^(r+4) := by
  induction r with
  | zero =>
    simp only [Nat.zero_add]
    have hh : 8 ≤ p^3 := by exact Nat.pow_le_pow_left hp 3
    calc 6*p ≤ p^3*p := Nat.mul_le_mul_right p (by omega)
         _ = p^4 := by ring
  | succ r ih =>
    have h1 : (r+1+6)*p ≤ (r+6)*p*2 := by nlinarith
    calc _ ≤ (r+6)*p*2 := h1
         _ ≤ p^(r+4)*p := Nat.mul_le_mul ih hp
         _ = _ := by rw [← pow_succ]

theorem term_dvd (n k j : ℕ) (hlarge : 54 ≤ n+1) (hnp : ¬(n+1).Prime)
    (hnd : ¬∃ p : ℕ, p.Prime ∧ n+1=2*p) (hj : j ∈ Finset.Icc 1 k) (hk : k ≤ n) :
    n+1 ∣ (k.factorial / j) * (n-k).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p a hp ha
  have hp2 := hp.two_le
  by_cases ha0 : a=0
  · simp [ha0]
  have hdiv : p ∣ n+1 := dvd_trans (dvd_pow_self _ (by omega : a ≠ 0)) ha
  apply split_fac n k j p a hj hk hp.pos hdiv
  have hale := Nat.le_of_dvd (show 0<n+1 by omega) ha
  by_cases ha1 : a=1
  · subst a
    obtain ⟨t,ht⟩ := hdiv
    have ht3 : 3 ≤ t := by
      by_contra! hl
      interval_cases t
      · simp at ht
      · exact hnp (by simpa [ht] using hp)
      · exact hnd ⟨p,hp,by simpa [Nat.mul_comm] using ht⟩
    rw [ht]
    simpa [mul_comm] using Nat.mul_le_mul_left p ht3
  by_cases ha4 : 4 ≤ a
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ha4
    have he : a=r+4 := by omega
    rw [he] at hale ⊢
    exact le_trans (by simpa [Nat.add_assoc] using bigpow p r hp2) hale
  have hp2pow : 2 ≤ a := by omega
  have hsq := (Nat.pow_le_pow_right hp.pos hp2pow).trans hale
  by_cases hp10 : p ≤ 10
  · have h5 : (a+2)*p ≤ 5*10 := Nat.mul_le_mul (by omega) hp10
    omega
  · have h5 := Nat.mul_le_mul_right p (show a+2≤p by omega)
    rw [pow_two] at hsq
    omega
end A091529Factor


open Filter Topology Finset
namespace A091529Density

-- The use of Chebyshev's upper bound follows the prime-counting estimate in
-- proofs/oeis-a316942.lean, pc_div_tendsto (upstream); no imported problem theorem.
private theorem primeLimit : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  have hπ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hlim : Tendsto (fun n : ℕ => (Real.log 4 + 1) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n; positivity
  · filter_upwards [hπ, eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have bound : (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * n / Real.log (n : ℝ) := by simpa using h
    rw [div_le_iff₀ hn0]
    have e : (Real.log 4 + 1) / Real.log (n : ℝ) * (n : ℝ) = (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by ring
    rw [e]
    exact bound

private theorem cardBound (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → n < 54 ∨ (n+1).Prime ∨ ∃ p, Nat.Prime p ∧ n+1=2*p) (N : ℕ) :
    ((Icc 1 N).filter P).card ≤ 55 + 2*Nat.primeCounting N := by
  let s := N.primesLE.image (fun p => p - 1)
  let t := N.primesLE.image (fun p => 2*p - 1)
  have hs : ((Icc 1 N).filter P) ⊆ ((range 54 ∪ {N}) ∪ s) ∪ t := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    obtain ⟨_, hN⟩ := mem_Icc.mp hn
    by_cases eq : n=N
    · simp [eq]
    rcases h n hp with hsmall|hprime|⟨p,hp,he⟩
    · simp [mem_union, hsmall]
    · have : n ∈ s := mem_image.mpr ⟨n+1, Nat.mem_primesLE.mpr ⟨by omega,hprime⟩, by omega⟩
      simp [this]
    · have : n ∈ t := mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨by omega,hp⟩, by omega⟩
      simp [this]
  have a := card_le_card hs
  have b := card_union_le ((range 54 ∪ {N}) ∪ s) t
  have c := card_union_le (range 54 ∪ {N}) s
  have d := card_union_le (range 54) ({N} : Finset ℕ)
  have e : s.card ≤ N.primeCounting := Nat.primesLE_card_eq_primeCounting N ▸ card_image_le
  have f : t.card ≤ N.primeCounting := Nat.primesLE_card_eq_primeCounting N ▸ card_image_le
  simp only [card_range, card_singleton] at d
  omega

theorem density (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → n < 54 ∨ (n+1).Prime ∨ ∃ p, Nat.Prime p ∧ n+1=2*p) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter P).card : ℝ) / N) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (55:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => (2:ℝ)*((Nat.primeCounting n : ℝ)/n)) atTop (𝓝 0) := by
    simpa using primeLimit.const_mul (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [add_zero] using h₁.add h₂)
  · filter_upwards with n; positivity
  · filter_upwards with n
    have hn : (((Icc 1 n).filter P).card : ℝ) ≤ 55 + 2*(Nat.primeCounting n:ℝ) := by exact_mod_cast cardBound P h n
    convert div_le_div_of_nonneg_right hn (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) using 1 <;> ring

end A091529Density

open OMA.S_oeis_a091529 hiding main

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  apply A091529Density.density
  intro n hn
  by_contra! h
  obtain ⟨hs, hp, hd⟩ := h
  apply hn
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro k hk
  apply Finset.dvd_sum
  intro j hj
  exact A091529Factor.term_dvd n k j (by omega) hp (by simpa only [not_exists, not_and] using hd) hj (Finset.mem_Icc.mp hk).2
