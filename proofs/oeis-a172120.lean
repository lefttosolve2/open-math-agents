import OMAStatements.S_oeis_a172120

namespace OMA.X_oeis_a172120
open OMA.S_oeis_a172120

lemma mem_cand (k a : ℕ) :
    a ∈ (Finset.Icc 1 ((k - 1) / 2)).filter (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1)
      ↔ Admissible k a := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Admissible]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩

lemma two_le_kernel (k a : ℕ) (h : Admissible k a) : 2 ≤ kernel k a := by
  obtain ⟨h1, h2, -⟩ := h
  have hk : k ≠ 1 := by omega
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk
  have hne : a * (k - a) * k ≠ 0 := by
    have : 0 < a * (k - a) * k := by
      apply Nat.mul_pos (Nat.mul_pos h1 (by omega)) (by omega)
    omega
  have hmem : p ∈ (a * (k - a) * k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Dvd.dvd.mul_left hpk _, hne⟩
  have hdvd : p ∣ kernel k a := Finset.dvd_prod_of_mem (fun p => p) hmem
  have hpos : 0 < kernel k a :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  exact le_trans hp.two_le (Nat.le_of_dvd hpos hdvd)

lemma quality_le (k a x : ℕ) (ha : Admissible k a) (hx : Admissible k x) :
    quality k x ≤ quality k a ↔ kernel k a ≤ kernel k x := by
  have hk : (1 : ℝ) < k := by
    have : 1 < k := by obtain ⟨h1, h2, -⟩ := ha; omega
    exact_mod_cast this
  have ha2 : (2 : ℝ) ≤ kernel k a := by exact_mod_cast two_le_kernel k a ha
  have hx2 : (2 : ℝ) ≤ kernel k x := by exact_mod_cast two_le_kernel k x hx
  have hL : 0 < Real.log k := Real.log_pos hk
  have hu : 0 < Real.log (kernel k x) := Real.log_pos (by linarith)
  have hw : 0 < Real.log (kernel k a) := Real.log_pos (by linarith)
  unfold quality
  rw [div_le_div_iff_of_pos_left hL hu hw, Real.log_le_log_iff (by linarith) (by linarith)]
  exact Nat.cast_le

lemma min_iff (s : Finset ℕ) (g : ℕ → ℕ) (a : ℕ) (ha : a ∈ s) :
    ((g a : ℕ) : WithTop ℕ) = (s.image g).min ↔ ∀ x ∈ s, g a ≤ g x := by
  constructor
  · intro h x hx
    have := Finset.min_le (Finset.mem_image_of_mem g hx)
    rw [← h] at this
    exact WithTop.coe_le_coe.mp this
  · intro h
    apply le_antisymm
    · apply Finset.le_min
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact WithTop.coe_le_coe.mpr (h x hx)
    · exact Finset.min_le (Finset.mem_image_of_mem g ha)

end OMA.X_oeis_a172120

open OMA.S_oeis_a172120 OMA.X_oeis_a172120 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172120.main := by
  intro B k
  unfold termsThrough
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [show (2 ≤ _) ↔ (1 < _) from Iff.rfl, Finset.one_lt_card]
  constructor
  · rintro ⟨hk, a, ha, b, hb, hab⟩
    rw [Finset.mem_filter] at ha hb
    have haA := (mem_cand k a).mp ha.1
    have hbA := (mem_cand k b).mp hb.1
    have hamin := (min_iff _ (kernel k) a ha.1).mp ha.2
    have hbmin := (min_iff _ (kernel k) b hb.1).mp hb.2
    refine ⟨by omega, a, b, hab, haA, hbA, fun x hx => ⟨?_, ?_⟩⟩
    · exact (quality_le k a x haA hx).mpr (hamin x ((mem_cand k x).mpr hx))
    · exact (quality_le k b x hbA hx).mpr (hbmin x ((mem_cand k x).mpr hx))
  · rintro ⟨hk, a, b, hab, haA, hbA, h⟩
    refine ⟨by omega, a, ?_, b, ?_, hab⟩
    · rw [Finset.mem_filter]
      refine ⟨(mem_cand k a).mpr haA, (min_iff _ (kernel k) a ((mem_cand k a).mpr haA)).mpr ?_⟩
      intro x hx
      have hxA := (mem_cand k x).mp hx
      exact (quality_le k a x haA hxA).mp (h x hxA).1
    · rw [Finset.mem_filter]
      refine ⟨(mem_cand k b).mpr hbA, (min_iff _ (kernel k) b ((mem_cand k b).mpr hbA)).mpr ?_⟩
      intro x hx
      have hxA := (mem_cand k x).mp hx
      exact (quality_le k b x hbA hxA).mp (h x hxA).2
