import Research.BoundedBaseObstruction

namespace ManyFactorsAtBoundedBases

open Finset BoundedBaseObstruction

def value (h a : ℕ) := h*(a^h-1)+1

/-- A strictly larger value in this residue class acquires a new prime factor. -/
theorem factor_gain {x y : ℕ} (hx : 0 < x) (hxy : x < y) (he : y ≡ x [MOD x^2]) :
    x.primeFactors.card < y.primeFactors.card := by
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hxy.le).mp he.symm
  have hdiff : x + x^2*u = y := by omega
  have hfac : y = x*(x*u+1) := by rw [← hdiff]; ring
  have hopen : x*u+1 ≠ 1 := by
    intro h
    rw [h,Nat.mul_one] at hfac
    omega
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd hopen
  have hnq : q ∉ x.primeFactors := by
    intro hm
    have hxd := (Nat.mem_primeFactors.mp hm).2.1
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hxd u)).mp hdq)
  have hsubset : insert q x.primeFactors ⊆ y.primeFactors := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact Nat.mem_primeFactors.mpr ⟨hq, hfac ▸ dvd_mul_of_dvd_right hdq _, by omega⟩
    · exact Nat.primeFactors_mono (hfac ▸ dvd_mul_right _ _) (by omega) hr
  have h := card_le_card hsubset
  rw [card_insert_of_notMem hnq] at h
  omega

private theorem coprime_at {a h : ℕ} (ha : 0<a) (hh : 0<h) (he : h ≡ 2 [MOD a]) :
    a.Coprime (value h a) := by
  have hpow : a ∣ a^h := dvd_pow_self _ hh.ne'
  have hrest : value h a + h = h*a^h+1 := by
    have hp : 1 ≤ a^h := pow_pos ha _
    have e : h*(a^h-1) + h = h*a^h := by
      simpa only [Nat.mul_add,Nat.mul_one] using
        (congrArg (fun z : ℕ => h*z) (Nat.sub_add_cancel hp : a^h-1+1 = a^h))
    unfold value
    omega
  have hval : value h a + h ≡ 1 [MOD a] := by
    rw [hrest]
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpow h)).add_right 1
  have he2 := ((he.add_left (value h a)).symm.trans hval)
  have hdiv : a ∣ value h a + 1 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 he2)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right a (value h a))).mp
    ((Nat.gcd_dvd_left a (value h a)).trans hdiv))

private def stepSize (S : Finset ℕ) (h : ℕ) :=
  ∏ a ∈ S, a * ((value h a)^2 * ((value h a)^2).totient)

private theorem stepSize_pos (S : Finset ℕ) (hs : ∀ a ∈ S, 2≤a) (h : ℕ) :
    0 < stepSize S h := by
  apply Finset.prod_pos
  intro a ha
  have hv : 0 < (value h a)^2 := pow_pos (Nat.succ_pos _) _
  exact Nat.mul_pos (by have := hs a ha; omega) (Nat.mul_pos hv (Nat.totient_pos.mpr hv))

private theorem shift (S : Finset ℕ) (hs : ∀ a ∈ S, 2≤a) {a h t : ℕ} (ha : a∈S)
    (hh : 0<h) (he : h ≡ 2 [MOD a]) (ht : stepSize S h ∣ t) :
    (h+t ≡ 2 [MOD a]) ∧ value (h+t) a ≡ value h a [MOD (value h a)^2] := by
  have hd : a * ((value h a)^2 * ((value h a)^2).totient) ∣ t :=
    (Finset.dvd_prod_of_mem _ ha : _ ∣ stepSize S h).trans ht
  have h1 : a ∣ t := (dvd_mul_right _ _).trans hd
  have h2 := (dvd_mul_left _ _).trans hd
  have h3 : (value h a)^2 ∣ t := (dvd_mul_right _ _).trans h2
  have h4 : ((value h a)^2).totient ∣ t := (dvd_mul_left _ _).trans h2
  have hap : 0 < a := by have := hs a ha; omega
  refine ⟨?_, anchor_congr hap ((coprime_at hap hh he).pow_right 2) h3 h4⟩
  simpa only [Nat.add_zero] using ((Nat.modEq_zero_iff_dvd.mpr h1).add_left h).trans
    (show h+0 ≡ 2 [MOD a] by simpa using he)

private theorem anchor (S : Finset ℕ) (hs : ∀ a ∈ S, 2≤a) (k : ℕ) :
    ∃ h > 0, ∀ a ∈ S, h ≡ 2 [MOD a] ∧ k ≤ (value h a).primeFactors.card := by
  induction k with
  | zero => exact ⟨2,by decide,fun _ _ => ⟨Nat.ModEq.rfl,Nat.zero_le _⟩⟩
  | succ k ih =>
    obtain ⟨h,hh,hgood⟩ := ih
    let T := stepSize S h
    have hT : 0<T := stepSize_pos S hs h
    refine ⟨h+T,by omega,?_⟩
    intro a ha
    obtain ⟨he,hcount⟩ := hgood a ha
    obtain ⟨het,hv⟩ := shift S hs ha hh he (dvd_refl T)
    have hlt : value h a < value (h+T) a := value_strict_exp (hs a ha) hh (by omega)
    have hg := factor_gain (show 0 < value h a from Nat.succ_pos _) hlt hv
    exact ⟨het,by omega⟩

/-- On one arithmetic progression of exponents, every one of the selected bases
simultaneously supplies at least k distinct prime factors. -/
theorem simultaneous_factors (S : Finset ℕ) (k : ℕ) (hs : ∀ a ∈ S, 2 ≤ a) :
    ∃ h T : ℕ, 0 < h ∧ 0 < T ∧ ∀ j a : ℕ, a ∈ S →
      k ≤ ((h+j*T)*(a^(h+j*T)-1)+1).primeFactors.card := by
  obtain ⟨h,hh,hgood⟩ := anchor S hs k
  let T := stepSize S h
  refine ⟨h,T,hh,stepSize_pos S hs h,?_⟩
  intro j a ha
  obtain ⟨he,hc⟩ := hgood a ha
  have hv := (shift S hs ha hh he (dvd_mul_left T j)).2
  have hd := (hv.dvd_iff (dvd_pow_self (value h a) (by decide : 2 ≠ 0))).mpr dvd_rfl
  exact hc.trans (card_le_card (Nat.primeFactors_mono hd (Nat.succ_ne_zero _)))

end ManyFactorsAtBoundedBases
