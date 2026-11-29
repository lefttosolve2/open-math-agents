import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2
import Mathlib

lemma path_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    {R : ℕ → ℕ → Prop} (hR : ∀ x y, R x y → y ∈ S ∧ y ∣ 1 + x)
    {t f : ℕ} (ht : t ∈ S) (h : Relation.ReflTransGen R t f) :
    f ∈ S ∧ f ≤ t := by
  induction h with
  | refl => exact ⟨ht, le_rfl⟩
  | @tail x y hx hxy ih =>
    obtain ⟨hy, hd⟩ := hR x y hxy
    have hxP := hS x ih.1
    have hyP := hS y hy
    have hodd : Odd x := hxP.1.odd_of_ne_two (by omega)
    have hd2 : 2 ∣ 1 + x := by
      simpa [Nat.add_comm] using (even_iff_two_dvd.mp hodd.add_one)
    have hcop : Nat.Coprime 2 y :=
      (Nat.coprime_primes Nat.prime_two hyP.1).mpr (by omega)
    have hle : 2 * y ≤ 1 + x :=
      Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hd2 hd)
    exact ⟨hy, by omega⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro c hc hc2 a S
  dsimp only
  intro ha hS4 hsub hpr
  intro t ht f h q htf hfh hz hhq
  have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨(hpr p hp).1, (Finset.mem_Icc.mp (hsub hp)).1⟩
  have hf := path_le hS (fun _ _ h => h.1) ht htf
  have hq' := path_le hS (fun _ _ h => h.1) hfh.1.1 hhq
  obtain ⟨z, hzS, hzh⟩ := hz
  have hfP := hS f hf.1
  have hhP := hS h hfh.1.1
  have hzP := hS z hzS.1
  have hodd : Odd f := hfP.1.odd_of_ne_two (by omega)
  have hd2 : 2 ∣ 1 + f := by
    simpa [Nat.add_comm] using (even_iff_two_dvd.mp hodd.add_one)
  have hcop : Nat.Coprime h z :=
    (Nat.coprime_primes hhP.1 hzP.1).mpr (Ne.symm hzh)
  have hd : h * z ∣ 1 + f := hcop.mul_dvd_of_dvd_of_dvd hfh.1.2 hzS.2
  have hcz : Nat.Coprime 2 (h * z) :=
    Nat.Coprime.mul_right
      ((Nat.coprime_primes Nat.prime_two hhP.1).mpr (by omega))
      ((Nat.coprime_primes Nat.prime_two hzP.1).mpr (by omega))
  have hbound : 2 * (h * z) ≤ 1 + f :=
    Nat.le_of_dvd (by omega) (hcz.mul_dvd_of_dvd_of_dvd hd2 hd)
  have h6 : 6 * h ≤ 1 + f := by nlinarith
  refine ⟨0, 0, ?_⟩
  simp only [Nat.add_zero, pow_zero, mul_one]
  omega
