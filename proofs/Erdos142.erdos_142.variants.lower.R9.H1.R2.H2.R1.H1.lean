import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R9.H1.R2.H2.R1.H1:
-- Harmonic-weighted translate average on [2^(j/2), 2^j]
-- Credit: @jktcv2kz4f-cyber

namespace Erdos142Extremizer
open Erdos142

lemma exists_extremizer (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hne : {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht ⟨a, d, hcard, hmem⟩
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    simp at hcard
    rw [← hcard]; simp
  have hbdd : BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

lemma isAPFree_shift_add {k t : ℕ} {S : Finset ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (fun x => x + t) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro s hs ⟨a, d, hcard, hmem⟩
  by_cases hk : k ≤ 1
  · exact_mod_cast hk
  · by_cases hd : d = 0
    · subst hd
      have hsub : s ⊆ {a} := by
        intro x hx; rw [hmem] at hx; obtain ⟨n, _, rfl⟩ := hx; simp
      have hle : s.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
      change ENat.card s ≤ 1 at hle
      rwa [hcard] at hle
    · have ha_mem : a ∈ s := by rw [hmem]; exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
      have ha_img : a ∈ S.image (fun x => x + t) := by simpa using hs ha_mem
      obtain ⟨a0, _, ha0⟩ := Finset.mem_image.mp ha_img
      let s' : Set ℕ := {x | ∃ i : ℕ, i < k ∧ x = a0 + i * d}
      have hs'_sub : s' ⊆ (S : Set ℕ) := by
        rintro _ ⟨i, hi, rfl⟩
        have hmi : a + i * d ∈ s := by rw [hmem]; exact ⟨i, by exact_mod_cast hi, by simp⟩
        have him : a + i * d ∈ S.image (fun x => x + t) := by simpa using hs hmi
        obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp him
        have : y = a0 + i * d := by omega
        rwa [← this]
      have hs'_ap : s'.IsAPOfLength k := by
        refine ⟨a0, d, ?_, ?_⟩
        · let f : Fin k → ℕ := fun i => a0 + i.val * d
          have hfinj : Function.Injective f := fun i j hij =>
            Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel hij))
          have hs'_eq : s' = ((Finset.univ.image f : Finset ℕ) : Set ℕ) := by
            ext x; simp only [s', f, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h.symm⟩, fun ⟨y, hy⟩ => ⟨y.val, y.isLt, hy.symm⟩⟩
          rw [hs'_eq, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
              Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        · ext x; simp only [s', Set.mem_setOf_eq, smul_eq_mul]
          exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by exact_mod_cast hi, h.symm⟩,
                 fun ⟨n, hn, h⟩ => ⟨n, by exact_mod_cast hn, h.symm⟩⟩
      exact hfree s' hs'_sub hs'_ap

lemma shifted_extremizer (k N t : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Ioc t (t + N) ∧ (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k N
  refine ⟨S.image (fun x => x + t), ?_, isAPFree_shift_add hfree, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective _ (fun x y h => by omega), hcard]

end Erdos142Extremizer

namespace Erdos142TranslateAvg
open Erdos142 Filter Real

lemma isAPFree_translate_int {k : ℕ} {E : Finset ℕ} (hE : (E : Set ℕ).IsAPOfLengthFree k)
    (t : ℤ) {B : Finset ℕ} (hB : ∀ n ∈ B, ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t) :
    (B : Set ℕ).IsAPOfLengthFree k := by
  intro s hs ⟨a, d, hcard, hmem⟩
  by_cases hk : k ≤ 1
  · exact_mod_cast hk
  · by_cases hd : d = 0
    · subst hd
      have hsub : s ⊆ {a} := by
        intro x hx; rw [hmem] at hx; obtain ⟨n, _, rfl⟩ := hx; simp
      have hle : s.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
      change ENat.card s ≤ 1 at hle
      rwa [hcard] at hle
    · have ha_mem : a ∈ s := by rw [hmem]; exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
      have haB : a ∈ B := by simpa using hs ha_mem
      obtain ⟨e0, _, he0⟩ := hB a haB
      let f : Fin k → ℕ := fun i => e0 + i.val * d
      have hfinj : Function.Injective f := fun i j hij =>
        Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel hij))
      let s' : Set ℕ := ((Finset.univ.image f : Finset ℕ) : Set ℕ)
      have hs'_sub : s' ⊆ (E : Set ℕ) := by
        intro x hx
        simp only [s', Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx
        have hmi : a + i.val * d ∈ s := by rw [hmem]; exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
        have hmB : a + i.val * d ∈ B := by simpa using hs hmi
        obtain ⟨ei, hei, heiq⟩ := hB _ hmB
        have hEq : ei = e0 + i.val * d := by omega
        dsimp [f]; rwa [← hEq]
      have hs'_ap : s'.IsAPOfLength k := by
        refine ⟨e0, d, ?_, ?_⟩
        · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
              Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        · ext x; simp only [s', f, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_setOf_eq, smul_eq_mul]
          exact ⟨fun ⟨y, hy⟩ => ⟨y.val, by exact_mod_cast y.isLt, hy⟩,
                 fun ⟨n, hn, h⟩ => ⟨⟨n, by exact_mod_cast hn⟩, h⟩⟩
      exact hE s' hs'_sub hs'_ap

lemma sum_translate_identity {U E : Finset ℕ} {N : ℕ}
    (hU : ∀ n ∈ U, n ≤ N) (hE : E ⊆ Finset.Icc 1 N) (w : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      ∑ n ∈ U.filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t), w n =
    (E.card : ℝ) * ∑ n ∈ U, w n := by
  let shifts := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have h1 : ∀ t ∈ shifts,
      ∑ n ∈ U.filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t), w n =
      ∑ n ∈ U, if (∃ e ∈ E, (n : ℤ) = (e : ℤ) + t) then w n else 0 := fun t _ => by
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ n ∈ U,
      (∑ t ∈ shifts, if (∃ e ∈ E, (n : ℤ) = (e : ℤ) + t) then w n else 0) = (E.card : ℝ) * w n := by
    intro n hn
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (shifts.filter (fun t => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t)).card = E.card := by
      refine Finset.card_bij (fun t _ => ((n : ℤ) - t).toNat) ?_ ?_ ?_
      · intro t ht
        obtain ⟨_, e, he, hne⟩ := Finset.mem_filter.mp ht
        have : ((n : ℤ) - t).toNat = e := by omega
        rwa [this]
      · intro t1 ht1 t2 ht2 heq
        obtain ⟨_, e1, _, he1⟩ := Finset.mem_filter.mp ht1
        obtain ⟨_, e2, _, he2⟩ := Finset.mem_filter.mp ht2
        omega
      · intro e he
        have heI := Finset.mem_Icc.mp (hE he)
        have hnN := hU n hn
        refine ⟨(n : ℤ) - (e : ℤ), ?_, by omega⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, e, he, by ring⟩
    exact_mod_cast hcard
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]

lemma range_avg (k N : ℕ) (hN : 0 < N) (w : ℕ → ℝ) :
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * (∑ n ∈ B, w n) := by
  obtain ⟨E, hE_sub, hE_free, hE_card⟩ := Erdos142Extremizer.exists_extremizer k N
  let shifts := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hne : shifts.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image shifts
    (fun t => ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t), w n) hne
  let B := (Finset.range N).filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t)
  refine ⟨B, Finset.filter_subset _ _,
    isAPFree_translate_int hE_free t (fun n hn => (Finset.mem_filter.mp hn).2), ?_⟩
  have hid := sum_translate_identity (U := Finset.range N) (E := E) (N := N)
    (fun n hn => (Finset.mem_range.mp hn).le) hE_sub w
  have hcard : shifts.card = 2 * N := by
    have : (shifts.card : ℤ) = (N : ℤ) - (-(N : ℤ)) := by
      simp [shifts, Int.card_Ico]
    omega
  rw [hE_card] at hid
  calc (r k N : ℝ) * ∑ n ∈ Finset.range N, w n
      = ∑ t' ∈ shifts, ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t'), w n := hid.symm
    _ ≤ ∑ _t' ∈ shifts, ∑ n ∈ B, w n := Finset.sum_le_sum fun t' ht' => hmax t' ht'
    _ = (shifts.card : ℝ) * ∑ n ∈ B, w n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (N : ℝ)) * ∑ n ∈ B, w n := by rw [hcard]; push_cast; ring

lemma icc_avg (k N : ℕ) (hN : 0 < N) (w : ℕ → ℝ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * (∑ n ∈ A, w n) := by
  obtain ⟨E, hE_sub, hE_free, hE_card⟩ := Erdos142Extremizer.exists_extremizer k N
  let shifts := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hne : shifts.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image shifts
    (fun t => ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t), w n) hne
  let A := (Finset.Icc 1 N).filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t)
  refine ⟨A, Finset.filter_subset _ _,
    isAPFree_translate_int hE_free t (fun n hn => (Finset.mem_filter.mp hn).2), ?_⟩
  have hid := sum_translate_identity (U := Finset.Icc 1 N) (E := E) (N := N)
    (fun n hn => (Finset.mem_Icc.mp hn).2) hE_sub w
  have hcard : shifts.card = 2 * N := by
    have : (shifts.card : ℤ) = (N : ℤ) - (-(N : ℤ)) := by
      simp [shifts, Int.card_Ico]
    omega
  rw [hE_card] at hid
  calc (r k N : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n
      = ∑ t' ∈ shifts, ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∃ e ∈ E, (n : ℤ) = (e : ℤ) + t'), w n := hid.symm
    _ ≤ ∑ _t' ∈ shifts, ∑ n ∈ A, w n := Finset.sum_le_sum fun t' ht' => hmax t' ht'
    _ = (shifts.card : ℝ) * ∑ n ∈ A, w n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (N : ℝ)) * ∑ n ∈ A, w n := by rw [hcard]; push_cast; ring

lemma icc_avg_upper (k N : ℕ) (w : ℕ → ℝ) (C : ℝ) (hN : 0 < N) (_hC : 0 ≤ C)
    (hbound : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, w n ≤ C) :
    (r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * C) * (N : ℝ) := by
  obtain ⟨A, hA_sub, hA_free, hA_avg⟩ := icc_avg k N hN w
  have hle := hbound A hA_sub hA_free
  calc (r k N : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n
      ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n := hA_avg
    _ ≤ (2 * (N : ℝ)) * C := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 * C) * (N : ℝ) := by ring

lemma range_avg_telescope (k N : ℕ) (_hk : 3 ≤ k) (hN : 0 < N) (F : ℕ → ℝ) (_hF : Monotone F) (hF0 : F 0 = 0) :
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * F N ≤ 2 * (N : ℝ) * ∑ n ∈ B, (F (n + 1) - F n) := by
  obtain ⟨B, hB_sub, hB_free, hB_avg⟩ := range_avg k N hN (fun n => F (n + 1) - F n)
  rw [Finset.sum_range_sub F N, hF0, sub_zero] at hB_avg
  exact ⟨B, hB_sub, hB_free, hB_avg⟩

lemma sqrt_harmonic_avg :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 3 ≤ k →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc (Nat.sqrt N + 1) N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (r k N : ℝ) * Real.log (N : ℝ) / (5 * (N : ℝ)) ≤ ∑ a ∈ A, (a : ℝ)⁻¹ := by
  refine eventually_atTop.mpr ⟨1024, fun N hN1024 k _hk => ?_⟩
  let M : ℕ := Nat.sqrt N
  have hM_le : M ≤ N := Nat.sqrt_le_self N
  have hM_pos : 1 ≤ M := by
    have : 1 * 1 ≤ N := by omega
    exact Nat.le_sqrt.mpr this
  let w : ℕ → ℝ := fun n => if M < n then (n : ℝ)⁻¹ else 0
  obtain ⟨A0, hA0_sub, hA0_free, hA0_avg⟩ := icc_avg k N (by omega) w
  let A : Finset ℕ := A0.filter (fun n => M < n)
  have hA_sub : A ⊆ Finset.Icc (M + 1) N := by
    intro x hx
    obtain ⟨hx0, hxM⟩ := Finset.mem_filter.mp hx
    have hxI := Finset.mem_Icc.mp (hA0_sub hx0)
    exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
  have hA_free : (A : Set ℕ).IsAPOfLengthFree k := fun t ht hAP =>
    hA0_free t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ _))) hAP
  have hsumA : ∑ n ∈ A0, w n = ∑ a ∈ A, (a : ℝ)⁻¹ := by
    dsimp [w, A]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hsumU : ∑ n ∈ Finset.Icc 1 N, w n = ∑ n ∈ Finset.Icc (M + 1) N, (n : ℝ)⁻¹ := by
    dsimp [w]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  -- Telescope: sum_{n=M+1}^N (1/n) >= log(N+1) - log(M+1)
  have hharm : Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc (M + 1) N, (n : ℝ)⁻¹ := by
    have hstep : ∀ n ∈ Finset.Icc (M + 1) N,
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (n : ℝ)⁻¹ := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
      have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Real.log_div (by positivity) hn_pos.ne']
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
      have h3 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have htele : ∑ n ∈ Finset.Icc (M + 1) N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
      have hIcc : Finset.Icc (M + 1) N = Finset.Ico (M + 1) (N + 1) := rfl
      rw [hIcc]
      have hle : M + 1 ≤ N + 1 := by omega
      have hsub := Finset.sum_Ico_eq_sub (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) hle
      rw [hsub, Finset.sum_range_sub (fun n : ℕ => Real.log (n : ℝ)) (N + 1),
          Finset.sum_range_sub (fun n : ℕ => Real.log (n : ℝ)) (M + 1)]
      ring
    linarith [Finset.sum_le_sum hstep]
  have hlog_lb : (2 / 5 : ℝ) * Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc (M + 1) N, (n : ℝ)⁻¹ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hM2 : (M + 1 : ℕ) ^ 2 ≤ 4 * N := by
      have hsq : M * M ≤ N := Nat.sqrt_le N
      have h1 : (M + 1) * (M + 1) ≤ (2 * M) * (2 * M) := by nlinarith
      nlinarith
    have hlogM : 2 * Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log 4 + Real.log (N : ℝ) := by
      have h1 : (((M + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (N : ℝ) := by exact_mod_cast hM2
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_mul (by norm_num) hN_pos.ne', Nat.cast_ofNat] at h2
      exact h2
    have hlogN1 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast (Nat.le_succ N))
    have hlog4 : 5 * Real.log 4 ≤ Real.log (N : ℝ) := by
      have h45 : (4 : ℝ) ^ 5 ≤ (N : ℝ) := by
        have : 1024 ≤ N := hN1024
        exact_mod_cast (show 4 ^ 5 ≤ N by norm_num; omega)
      have h2 := Real.log_le_log (by positivity) h45
      rw [Real.log_pow] at h2
      push_cast at h2; linarith
    linarith
  refine ⟨A, hA_sub, hA_free, ?_⟩
  rw [hsumA, hsumU] at hA0_avg
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : (r k N : ℝ) * ((2 / 5 : ℝ) * Real.log (N : ℝ)) ≤ (2 * (N : ℝ)) * ∑ a ∈ A, (a : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _)).trans hA0_avg
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (N : ℝ))]
  nlinarith

end Erdos142TranslateAvg

namespace Erdos142Wave6B
open Erdos142 Filter Real Finset
open scoped Topology BigOperators Classical

lemma exists_maxAPFreeCard_attainer {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (k : ℕ) (s : Finset α) :
    ∃ A : Finset α, A ⊆ s ∧ (A : Set α).IsAPOfLengthFree k ∧ A.card = s.maxAPFreeCard k := by
  let F := s.powerset.filter (fun t : Finset α => (t : Set α).IsAPOfLengthFree k)
  have hne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, ?_⟩⟩
    intro t ht ⟨a, _, hcard, _⟩
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp at hcard; exact (hk0 (Nat.cast_injective hcard.symm)).elim
  obtain ⟨A, hAF, hmax⟩ := Finset.exists_max_image F Finset.card hne
  obtain ⟨hAp, hAfree⟩ := Finset.mem_filter.mp hAF
  refine ⟨A, Finset.mem_powerset.mp hAp, hAfree, ?_⟩
  unfold Finset.maxAPFreeCard
  apply le_antisymm
  · exact Finset.le_sup (f := Finset.card) hAF
  · exact Finset.sup_le fun t ht => hmax t ht

-- 1. R12.H2.R1.H2.R1.H2
lemma w6b_r12_h2 (k N q : ℕ) (hk : 3 ≤ k) (hq : 2 * N < q + 1) :
    (Finset.Icc 1 N).maxAPFreeCard k ≤ (Finset.univ : Finset (ZMod (q + 1))).maxAPFreeCard k := by
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_maxAPFreeCard_attainer k (Finset.Icc 1 N)
  rw [← hScard]
  let A : Finset (ZMod (q + 1)) := S.image (fun x : ℕ => ((x - 1 : ℕ) : ZMod (q + 1)))
  have hAcard : A.card = S.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxI := Finset.mem_Icc.mp (hSsub hx)
    have hyI := Finset.mem_Icc.mp (hSsub hy)
    have hv := congrArg ZMod.val hxy
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hno_pos : ∀ a d : ZMod (q + 1), 0 < d.val → d.val ≤ N →
      (∀ i < k, a + (i : ℕ) • d ∈ A) → False := by
    intro a d hd0 hdN hAP
    have hval_A : ∀ z ∈ A, z.val < N ∧ z.val + 1 ∈ S := by
      intro z hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
      have hxI := Finset.mem_Icc.mp (hSsub hxS)
      have hv : (((x - 1 : ℕ) : ZMod (q + 1))).val = x - 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hv]; exact ⟨by omega, by rwa [Nat.sub_add_cancel hxI.1]⟩
    have hind : ∀ i < k, (a + i • d).val = a.val + i * d.val ∧ a.val + i * d.val < N := by
      intro i
      induction i with
      | zero =>
        intro hi; simp only [zero_smul, add_zero, zero_mul]
        exact ⟨trivial, (hval_A a (by simpa using hAP 0 hi)).1⟩
      | succ i ih =>
        intro hi
        obtain ⟨hprev, hprevN⟩ := ih (by omega)
        have hstep : a + (i + 1) • d = (a + i • d) + d := by rw [add_smul, one_smul, add_assoc]
        have hlt : (a + i • d).val + d.val < q + 1 := by omega
        have hv : (a + (i + 1) • d).val = a.val + (i + 1) * d.val := by
          rw [hstep, ZMod.val_add, Nat.mod_eq_of_lt hlt, hprev]; ring
        have hN' := (hval_A _ (hAP (i + 1) hi)).1
        exact ⟨hv, by omega⟩
    have hSin : ∀ i < k, (a.val + 1) + i * d.val ∈ S := fun i hi => by
      have hmem := (hval_A _ (hAP i hi)).2
      rw [(hind i hi).1] at hmem
      have : a.val + i * d.val + 1 = a.val + 1 + i * d.val := by omega
      rwa [← this]
    let f : Fin k → ℕ := fun i => (a.val + 1) + i.val * d.val
    have hfinj : Function.Injective f := fun i1 i2 h => Fin.ext (Nat.eq_of_mul_eq_mul_right hd0 (Nat.add_left_cancel h))
    let t : Set ℕ := ((Finset.univ.image f : Finset ℕ) : Set ℕ)
    have ht_sub : t ⊆ (S : Set ℕ) := by
      intro x hx; simp only [t, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx; exact Finset.mem_coe.mpr (hSin i.val i.isLt)
    have ht_ap : t.IsAPOfLength k := by
      refine ⟨a.val + 1, d.val, ?_, ?_⟩
      · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      · ext x; simp only [t, f, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq, smul_eq_mul]
        exact ⟨fun ⟨y, hy⟩ => ⟨y.val, by exact_mod_cast y.isLt, hy⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, by exact_mod_cast hn⟩, h⟩⟩
    have hle := hSfree t ht_sub ht_ap
    have : ¬ ((k : ℕ) : ℕ∞) ≤ 1 := by exact_mod_cast (show ¬ k ≤ 1 by omega)
    exact this hle
  have hAfree : (A : Set (ZMod (q + 1))).IsAPOfLengthFree k := by
    intro t ht ⟨a, d, hcard, hmem⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hsub : t ⊆ {a} := by intro x hx; rw [hmem] at hx; obtain ⟨n, _, rfl⟩ := hx; simp
      have hle : t.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
      change ENat.card t ≤ 1 at hle; rwa [hcard] at hle
    · exfalso
      have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 => hd0 ((ZMod.val_eq_zero d).mp h0)
      have hd_lt : d.val < q + 1 := d.val_lt
      have hAP : ∀ i < k, a + i • d ∈ A := fun i hi =>
        Finset.mem_coe.mp (ht (by rw [hmem]; exact ⟨i, by exact_mod_cast hi, rfl⟩))
      by_cases hleN : d.val ≤ N
      · exact hno_pos a d hd_pos hleN hAP
      · have hneg_val : (-d).val = q + 1 - d.val := by rw [ZMod.neg_val, if_neg hd0]
        by_cases hnegN : (-d).val ≤ N
        · refine hno_pos (a + (k - 1) • d) (-d) (by omega) hnegN fun i hi => ?_
          have heq' : a + (k - 1) • d + i • (-d) = a + (k - 1 - i) • d := by
            have h1 : (k - 1 - i) • d + i • d = (k - 1) • d := by rw [← add_smul, Nat.sub_add_cancel (by omega)]
            rw [smul_neg, ← h1]; abel
          rw [heq']; exact hAP (k - 1 - i) (by omega)
        · -- Both d.val > N and (q + 1 - d.val) > N! Then (a + d).val cannot be < N!
          have haA : a ∈ A := by simpa using hAP 0 (by omega)
          have ha1A : a + d ∈ A := by simpa using hAP 1 (by omega)
          obtain ⟨x0, hx0, hx0eq⟩ := Finset.mem_image.mp haA
          obtain ⟨x1, hx1, hx1eq⟩ := Finset.mem_image.mp ha1A
          have hx0I := Finset.mem_Icc.mp (hSsub hx0)
          have hx1I := Finset.mem_Icc.mp (hSsub hx1)
          have ha_val : a.val < N := by
            rw [← hx0eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
          have ha1_val : (a + d).val < N := by
            rw [← hx1eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
          rw [ZMod.val_add] at ha1_val
          by_cases hwrap : a.val + d.val < q + 1
          · rw [Nat.mod_eq_of_lt hwrap] at ha1_val; omega
          · have hsub_lt : a.val + d.val - (q + 1) < q + 1 := by omega
            have hmod : (a.val + d.val) % (q + 1) = a.val + d.val - (q + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
            rw [hmod] at ha1_val; omega
  rw [← hAcard]
  unfold Finset.maxAPFreeCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hAfree⟩)

-- Helper: modular AP in Icc 1 N mod M (with 2*N <= M) lifts to genuine N-AP!
lemma mod_ap_lift {N M k b s : ℕ} (hM : 2 * N ≤ M) (hk : 2 ≤ k) (hs0 : 0 < s) (hsM : s < M)
    (hin : ∀ j < k, (b + j * s) % M ∈ Finset.Icc 1 N) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j < k, ∃ i < k, a + j * d = (b + i * s) % M := by
  have hr_step : ∀ j, (b + (j + 1) * s) % M = ((b + j * s) % M + s) % M := fun j =>
    calc (b + (j + 1) * s) % M = (b + j * s + s) % M := by congr 1; ring
      _ = ((b + j * s) % M + s % M) % M := Nat.add_mod _ _ _
      _ = ((b + j * s) % M % M + s % M) % M := by rw [Nat.mod_mod]
      _ = ((b + j * s) % M + s) % M := (Nat.add_mod _ _ _).symm
  have h0 := Finset.mem_Icc.mp (hin 0 (by omega))
  have h1 := Finset.mem_Icc.mp (hin 1 (by omega))
  by_cases hsN : s < N
  · -- Positive direction, zero wraparound!
    have hind : ∀ j < k, (b + j * s) % M = b % M + j * s := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hprevN := (Finset.mem_Icc.mp (hin j (by omega))).2
        rw [hr_step j, hprev, Nat.mod_eq_of_lt (by omega)]
        ring
    refine ⟨b % M, s, hs0, fun j hj => ⟨j, hj, (hind j hj).symm⟩⟩
  · -- Check if M - s < N!
    by_cases hrev : M - s < N
    · let d := M - s
      have hd0 : 0 < d := by dsimp [d]; omega
      have hback : ∀ j, j + 1 < k → (b + j * s) % M = (b + (j + 1) * s) % M + d := by
        intro j hj
        have hjI := Finset.mem_Icc.mp (hin j (by omega))
        have hj1I := Finset.mem_Icc.mp (hin (j + 1) hj)
        have hmod : ((b + (j + 1) * s) % M + d) % M = (b + j * s) % M := by
          rw [hr_step j, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          have : s + d = M := by dsimp [d]; omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
        rw [Nat.mod_eq_of_lt (by dsimp [d]; omega)] at hmod
        exact hmod.symm
      have hind : ∀ j < k, (b + (k - 1 - j) * s) % M = (b + (k - 1) * s) % M + j * d := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hstep := hback (k - 1 - (j + 1)) (by omega)
          have hidx : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
          rw [hidx, hprev] at hstep
          rw [hstep]; ring
      refine ⟨(b + (k - 1) * s) % M, d, hd0, fun j hj => ⟨k - 1 - j, by omega, (hind j hj).symm⟩⟩
    · -- Impossible: N <= s and N <= M - s, so (b%M + s) % M cannot be in Icc 1 N!
      have hstep0 := hr_step 0
      simp only [zero_mul, add_zero, zero_add, one_mul] at h0 h1 hstep0
      rw [hstep0] at h1
      by_cases hlt : b % M + s < M
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hmod : (b % M + s) % M = b % M + s - M := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1; omega

-- 2. R30.H1.R1.H1.R1.H2
lemma w6b_r30_h1 (N : ℕ) (hN : 0 < N) (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ Finset.Icc 1 N, f x ∈ T) :
    ∃ (U : Finset ℕ) (g : ℕ → ℕ), U.card ≤ 2 * T.card ∧ (∀ x < 2 * N, g x ∈ U) ∧
      ∀ k b s : ℕ, 2 ≤ k → 0 < s → s < 2 * N →
        (∀ j < k, g ((b + j * s) % (2 * N)) = g (b % (2 * N))) →
        ∃ a d c : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ Finset.Icc 1 N ∧ f (a + j * d) = c := by
  let M : ℕ := T.sup id + 1
  have hMgt : ∀ y ∈ T, y < M := fun y hy => Nat.lt_succ_of_le (Finset.le_sup (f := id) hy)
  let U : Finset ℕ := T ∪ T.image (· + M)
  let g : ℕ → ℕ := fun x =>
    if 1 ≤ x ∧ x ≤ N then f x
    else if x = 0 then f N + M
    else f (x - N) + M
  refine ⟨U, g, ?_, ?_, ?_⟩
  · have h1 := Finset.card_union_le T (T.image (· + M))
    have h2 : (T.image (· + M)).card ≤ T.card := Finset.card_image_le
    dsimp only [U]
    omega
  · intro x hx
    dsimp [g]
    split_ifs with h1 h2
    · exact Finset.mem_union_left _ (hf x (Finset.mem_Icc.mpr h1))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f N, hf N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f (x - N), hf (x - N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩)
  · intro k b s hk hs0 hs2N hmono
    have h0_lt : b % (2 * N) < 2 * N := Nat.mod_lt b (by omega)
    by_cases h0in : 1 ≤ b % (2 * N) ∧ b % (2 * N) ≤ N
    · -- All (b + j*s) % (2*N) are in Icc 1 N and have f = f (b % (2*N))!
      have hall : ∀ j < k, (b + j * s) % (2 * N) ∈ Finset.Icc 1 N ∧ f ((b + j * s) % (2 * N)) = f (b % (2 * N)) := by
        intro j hj
        have hgj := hmono j hj
        have hlt := Nat.mod_lt (b + j * s) (by omega : 0 < 2 * N)
        have hgb : g (b % (2 * N)) = f (b % (2 * N)) := by dsimp [g]; rw [if_pos h0in]
        have hfb_lt : f (b % (2 * N)) < M := hMgt _ (hf _ (Finset.mem_Icc.mpr h0in))
        rw [hgb] at hgj
        dsimp [g] at hgj
        split_ifs at hgj with h1 h2
        · exact ⟨Finset.mem_Icc.mpr h1, hgj⟩
        · omega
        · omega
      obtain ⟨a, d, hd, hlift⟩ := mod_ap_lift (le_refl (2 * N)) hk hs0 hs2N (fun j hj => (hall j hj).1)
      refine ⟨a, d, f (b % (2 * N)), hd, fun j hj => ?_⟩
      obtain ⟨i, hi, heq⟩ := hlift j hj
      rw [heq]; exact hall i hi
    · -- All (b + j*s) % (2*N) are outside Icc 1 N; shift by +N mod (2*N) into Icc 1 N!
      let b' := b + N
      have hshift_in : ∀ x < 2 * N, ¬ (1 ≤ x ∧ x ≤ N) → (x + N) % (2 * N) ∈ Finset.Icc 1 N ∧ g x = f ((x + N) % (2 * N)) + M := by
        intro x hx hnot
        by_cases hx0 : x = 0
        · subst hx0
          have hmod : (0 + N) % (2 * N) = N := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; refine ⟨Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, ?_⟩
          simp [g, hnot]
        · have hmod : (x + N) % (2 * N) = x - N := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod]; refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          simp [g, hnot, hx0]
      have h0sh := hshift_in (b % (2 * N)) h0_lt h0in
      have hall : ∀ j < k, (b' + j * s) % (2 * N) ∈ Finset.Icc 1 N ∧
          f ((b' + j * s) % (2 * N)) = f ((b % (2 * N) + N) % (2 * N)) := by
        intro j hj
        have hgj := hmono j hj
        have hlt := Nat.mod_lt (b + j * s) (by omega : 0 < 2 * N)
        have hnotj : ¬ (1 ≤ (b + j * s) % (2 * N) ∧ (b + j * s) % (2 * N) ≤ N) := by
          intro h1
          have h1' : g ((b + j * s) % (2 * N)) = f ((b + j * s) % (2 * N)) := by dsimp [g]; rw [if_pos h1]
          have hltM := hMgt _ (hf _ (Finset.mem_Icc.mpr h1))
          rw [h1', h0sh.2] at hgj; omega
        have hjsh := hshift_in ((b + j * s) % (2 * N)) hlt hnotj
        have hmod_eq : (b' + j * s) % (2 * N) = ((b + j * s) % (2 * N) + N) % (2 * N) :=
          calc (b' + j * s) % (2 * N) = (b + j * s + N) % (2 * N) := by dsimp [b']; congr 1; ring
            _ = ((b + j * s) % (2 * N) + N % (2 * N)) % (2 * N) := Nat.add_mod _ _ _
            _ = ((b + j * s) % (2 * N) % (2 * N) + N % (2 * N)) % (2 * N) := by rw [Nat.mod_mod]
            _ = ((b + j * s) % (2 * N) + N) % (2 * N) := (Nat.add_mod _ _ _).symm
        rw [hmod_eq]
        refine ⟨hjsh.1, ?_⟩
        rw [hjsh.2, h0sh.2] at hgj; omega
      obtain ⟨a, d, hd, hlift⟩ := mod_ap_lift (le_refl (2 * N)) hk hs0 hs2N (fun j hj => (hall j hj).1)
      refine ⟨a, d, f ((b % (2 * N) + N) % (2 * N)), hd, fun j hj => ?_⟩
      obtain ⟨i, hi, heq⟩ := hlift j hj
      rw [heq]; exact hall i hi

-- 3. R30.H2.R1.H1.R1.H2
lemma w6b_r30_h2 (N k b s : ℕ) (hk : 2 ≤ k) (hs0 : 0 < s) (hsM : s < 4 * N + 1)
    (hin : ∀ j < k, (b + j * s) % (4 * N + 1) ∈ Finset.Icc 1 N) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j < k, ∃ i < k, a + j * d = (b + i * s) % (4 * N + 1) :=
  mod_ap_lift (by omega : 2 * N ≤ 4 * N + 1) hk hs0 hsM hin

-- 4. R4.H1.R1.H2.R1.H2
lemma w6b_r4_h2 (k N : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = (Finset.Icc 1 N).maxAPFreeCard k ∧
      ((A ×ˢ Finset.range (N + 1)).filter (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card = A.card := by
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := exists_maxAPFreeCard_attainer k (Finset.Icc 1 N)
  refine ⟨A, hAsub, hAcard, ?_⟩
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p1 hp1 p2 hp2 hfst
    have hnd0 : ∀ p ∈ (A ×ˢ Finset.range (N + 1)).filter (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A), p.2 = 0 := by
      intro p hp
      by_contra hd
      have hpos : 0 < p.2 := Nat.pos_of_ne_zero hd
      have hAP := (Finset.mem_filter.mp hp).2
      let f : Fin k → ℕ := fun i => p.1 + i.val * p.2
      have hfinj : Function.Injective f := fun i1 i2 h => Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h))
      let t : Set ℕ := ((Finset.univ.image f : Finset ℕ) : Set ℕ)
      have ht_sub : t ⊆ (A : Set ℕ) := by
        intro x hx; simp only [t, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx; exact Finset.mem_coe.mpr (hAP i.val (Finset.mem_range.mpr i.isLt))
      have ht_ap : t.IsAPOfLength k := by
        refine ⟨p.1, p.2, ?_, ?_⟩
        · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        · ext x; simp only [t, f, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq, smul_eq_mul]
          exact ⟨fun ⟨y, hy⟩ => ⟨y.val, by exact_mod_cast y.isLt, hy⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, by exact_mod_cast hn⟩, h⟩⟩
      have hle := hAfree t ht_sub ht_ap
      have : ¬ ((k : ℕ) : ℕ∞) ≤ 1 := by exact_mod_cast (show ¬ k ≤ 1 by omega)
      exact this hle
    exact Prod.ext hfst ((hnd0 p1 hp1).trans (hnd0 p2 hp2).symm)
  · intro a ha
    refine ⟨(a, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩, fun i _ => by simpa using ha⟩, rfl⟩

-- 5. R60.H2.R1.H2.R1.H2
lemma w6b_r60_h2 (k : ℕ) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) * Real.log (N : ℝ) ≤
        4 * (N : ℝ) * (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (10000 : ℕ), hlog.eventually_ge_atTop 40] with N hN10000 hlog40 A hA hAfree
  let M1 : ℕ := Nat.sqrt N + 1
  let M2 : ℕ := N / 4
  have hsqrt_le : Nat.sqrt N ≤ N / 100 := by
    have : 100 * Nat.sqrt N ≤ N := by
      have h1 := Nat.sqrt_le N
      have h2 : 100 ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
      nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by omega)
  have hM12 : M1 ≤ M2 := by dsimp [M1, M2]; omega
  -- Step 1: For every L in [M1, M2], A.card / L <= (5/4) * N * r k L / L^2!
  have hcard_le : ∀ L ∈ Finset.Icc M1 M2,
      (A.card : ℝ) / (L : ℝ) ≤ (5 / 4 : ℝ) * (N : ℝ) * ((r k L : ℝ) / (L : ℝ) ^ 2) := by
    intro L hL
    have hLI := Finset.mem_Icc.mp hL
    have hLpos : 1 ≤ L := by dsimp [M1] at hLI; omega
    let q := N / L + 1
    have hA_le_q : A.card ≤ q * r k L := by
      have hcov : A ⊆ (Finset.range q).biUnion (fun j => A.filter (fun x => j * L < x ∧ x ≤ (j + 1) * L)) := by
        intro x hx
        have hxI := Finset.mem_Icc.mp (hA hx)
        refine Finset.mem_biUnion.mpr ⟨(x - 1) / L, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
        · have : (x - 1) / L ≤ N / L := Nat.div_le_div_right (by omega)
          dsimp [q]; omega
        · have := Nat.div_mul_le_self (x - 1) L; omega
        · have := Nat.lt_div_mul_add (a := x - 1) (b := L) hLpos
          have h1 : ((x - 1) / L + 1) * L = (x - 1) / L * L + L := by ring
          omega
      have hblk : ∀ j ∈ Finset.range q, (A.filter (fun x => j * L < x ∧ x ≤ (j + 1) * L)).card ≤ r k L := by
        intro j _
        let B := (A.filter (fun x => j * L < x ∧ x ≤ (j + 1) * L)).image (fun x => x - j * L)
        have hBcard : B.card = (A.filter (fun x => j * L < x ∧ x ≤ (j + 1) * L)).card :=
          Finset.card_image_of_injOn fun x hx y hy hxy => by
            have := (Finset.mem_filter.mp hx).2.1; have := (Finset.mem_filter.mp hy).2.1; omega
        have hBsub : B ⊆ Finset.Icc 1 L := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have h := (Finset.mem_filter.mp hx).2
          have : (j + 1) * L = j * L + L := by ring
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hBfree : (B : Set ℕ).IsAPOfLengthFree k := by
          intro t ht ⟨a, d, hcard, hmem⟩
          let f : ℕ → ℕ := fun y => y + j * L
          have hsub : f '' t ⊆ (A : Set ℕ) := by
            rintro _ ⟨y, hy, rfl⟩
            obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht hy))
            have h := Finset.mem_filter.mp hx
            have : f y = x := by dsimp [f]; omega
            exact Finset.mem_coe.mpr (this ▸ h.1)
          have hcard' : ENat.card (f '' t) = k := by
            rw [ENat.card_congr (Equiv.Set.image f t (fun _ _ h => by dsimp [f] at h; omega)).symm, hcard]
          have hmem' : f '' t = {x : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), a + j * L + n • d = x} := by
            ext x; simp only [Set.mem_image, hmem, Set.mem_ofPred_eq, smul_eq_mul, f]
            exact ⟨fun ⟨_, ⟨n, hn, rfl⟩, hx⟩ => ⟨n, hn, by omega⟩, fun ⟨n, hn, hx⟩ => ⟨a + n * d, ⟨n, hn, rfl⟩, by omega⟩⟩
          exact hAfree (f '' t) hsub ⟨a + j * L, d, hcard', hmem'⟩
        rw [← hBcard]
        apply le_csSup
        · refine ⟨L, ?_⟩; rintro _ ⟨S, hS, _, rfl⟩; exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 L)
        · exact ⟨B, hBsub, hBfree, rfl⟩
      calc A.card ≤ ∑ j ∈ Finset.range q, (A.filter (fun x => j * L < x ∧ x ≤ (j + 1) * L)).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range q, r k L := Finset.sum_le_sum hblk
        _ = q * r k L := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hq_le : (q : ℝ) ≤ (5 / 4 : ℝ) * (N : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hLposR]
      have h4L : 4 * L ≤ N := by dsimp [M2] at hLI; omega
      have hnat : 4 * (q * L) ≤ 5 * N := by
        have h1 : N / L * L ≤ N := Nat.div_mul_le_self N L
        dsimp [q]; nlinarith
      have hR : 4 * ((q : ℝ) * (L : ℝ)) ≤ 5 * (N : ℝ) := by exact_mod_cast hnat
      linarith
    have hAR : (A.card : ℝ) ≤ ((5 / 4 : ℝ) * (N : ℝ) / (L : ℝ)) * (r k L : ℝ) :=
      (by exact_mod_cast hA_le_q : (A.card : ℝ) ≤ (q : ℝ) * (r k L : ℝ)).trans
        (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _))
    calc (A.card : ℝ) / (L : ℝ) ≤ (((5 / 4 : ℝ) * (N : ℝ) / (L : ℝ)) * (r k L : ℝ)) / (L : ℝ) :=
          div_le_div_of_nonneg_right hAR hLposR.le
      _ = (5 / 4 : ℝ) * (N : ℝ) * ((r k L : ℝ) / (L : ℝ) ^ 2) := by ring
  -- Step 2: sum_{L=M1}^{M2} (1 / L) >= log(M2 + 1) - log(M1) >= (2/5) * log N!
  have hharm : (2 / 5 : ℝ) * Real.log (N : ℝ) ≤ ∑ L ∈ Finset.Icc M1 M2, (1 : ℝ) / (L : ℝ) := by
    have hstep : ∀ L ∈ Finset.Icc M1 M2, Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ) ≤ (1 : ℝ) / (L : ℝ) := by
      intro L hL
      have hL1 : 1 ≤ L := by have := (Finset.mem_Icc.mp hL).1; dsimp [M1] at this; omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      rw [← Real.log_div (by positivity) hLpos.ne']
      have hdiv : ((L + 1 : ℕ) : ℝ) / (L : ℝ) = 1 + 1 / (L : ℝ) := by push_cast; field_simp [hLpos.ne']
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have htelesc : Real.log ((M2 + 1 : ℕ) : ℝ) - Real.log (M1 : ℝ) =
        ∑ L ∈ Finset.Icc M1 M2, (Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ)) := by
      have h1 : ∑ L ∈ Finset.Icc M1 M2, (Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ)) =
          ∑ i ∈ Finset.range (M2 + 1 - M1), (Real.log ((M1 + (i + 1) : ℕ) : ℝ) - Real.log ((M1 + i : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun L _ => L - M1) ?_ ?_ ?_ ?_
        · intro L hL; have h := Finset.mem_Icc.mp hL; exact Finset.mem_range.mpr (by omega)
        · intro L1 hL1 L2 hL2 heq; have := (Finset.mem_Icc.mp hL1).1; have := (Finset.mem_Icc.mp hL2).1; omega
        · intro i hi; refine ⟨M1 + i, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩
        · intro L hL; have h := (Finset.mem_Icc.mp hL).1
          have h1' : M1 + (L - M1) = L := by omega
          have h2' : M1 + (L - M1 + 1) = L + 1 := by omega
          rw [h1', h2']
      rw [h1, Finset.sum_range_sub (fun i => Real.log ((M1 + i : ℕ) : ℝ))]
      have htop : M1 + (M2 + 1 - M1) = M2 + 1 := by omega
      rw [htop, add_zero]
    have hsum_ge : Real.log ((M2 + 1 : ℕ) : ℝ) - Real.log (M1 : ℝ) ≤ ∑ L ∈ Finset.Icc M1 M2, (1 : ℝ) / (L : ℝ) :=
      htelesc ▸ Finset.sum_le_sum hstep
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hM2_ge : (N : ℝ) / 4 ≤ ((M2 + 1 : ℕ) : ℝ) := by
      have : N ≤ 4 * (M2 + 1) := by dsimp [M2]; omega
      have : (N : ℝ) ≤ 4 * ((M2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hM1_le : (M1 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have h1 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt h1
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ N by omega))
      dsimp [M1]; push_cast; linarith
    have hlogM2 : Real.log (N : ℝ) - Real.log 4 ≤ Real.log ((M2 + 1 : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hM2_ge
      rwa [Real.log_div hNpos.ne' (by norm_num)] at this
    have hlogM1 : Real.log (M1 : ℝ) ≤ Real.log 2 + Real.log (N : ℝ) / 2 := by
      have hM1pos : (0 : ℝ) < (M1 : ℝ) := by dsimp [M1]; positivity
      have h1 := Real.log_le_log hM1pos hM1_le
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hNpos).ne', Real.log_sqrt hNpos.le] at h1
      exact h1
    have hlog4 : Real.log 4 ≤ 2 := by
      have he : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]; nlinarith
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) he
        _ = 2 := Real.log_exp 2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.exp_one_gt_d9
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith)
        _ = 1 := Real.log_exp 1
    linarith
  have hsubI : Finset.Icc M1 M2 ⊆ Finset.Icc (Nat.sqrt N + 1) N := fun L hL => by
    have h := Finset.mem_Icc.mp hL; dsimp [M1, M2] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  have hsum_all : (A.card : ℝ) * ((2 / 5 : ℝ) * Real.log (N : ℝ)) ≤
      (5 / 4 : ℝ) * (N : ℝ) * (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2) := by
    calc (A.card : ℝ) * ((2 / 5 : ℝ) * Real.log (N : ℝ))
        ≤ (A.card : ℝ) * ∑ L ∈ Finset.Icc M1 M2, (1 : ℝ) / (L : ℝ) :=
            mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg _)
      _ = ∑ L ∈ Finset.Icc M1 M2, (A.card : ℝ) / (L : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ => by ring
      _ ≤ ∑ L ∈ Finset.Icc M1 M2, (5 / 4 : ℝ) * (N : ℝ) * ((r k L : ℝ) / (L : ℝ) ^ 2) :=
            Finset.sum_le_sum hcard_le
      _ = (5 / 4 : ℝ) * (N : ℝ) * ∑ L ∈ Finset.Icc M1 M2, (r k L : ℝ) / (L : ℝ) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (5 / 4 : ℝ) * (N : ℝ) * ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity) (by positivity)
  have hSnn : 0 ≤ (N : ℝ) * (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

-- 6. R99.H1.R1.H1.R1.H2
lemma w6b_r99_h2 (k p : ℕ) (hk : 3 ≤ k) (hp : p.Prime) (B : Finset (ZMod p))
    (hB : (B : Set (ZMod p)).IsAPOfLengthFree k) (w : ℕ → ℝ) :
    ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
      (B.card : ℝ) * (∑ n ∈ Finset.Icc 1 p, w n) ≤ (p : ℝ) * ∑ n ∈ A, w n := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let A_of : ZMod p → Finset ℕ := fun t => (Finset.Icc 1 p).filter (fun n => (n : ZMod p) + t ∈ B)
  have hsum : ∑ t : ZMod p, ∑ n ∈ A_of t, w n = (B.card : ℝ) * ∑ n ∈ Finset.Icc 1 p, w n := by
    have h1 : ∀ t : ZMod p, ∑ n ∈ A_of t, w n = ∑ n ∈ Finset.Icc 1 p, if (n : ZMod p) + t ∈ B then w n else 0 :=
      fun t => Finset.sum_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ n ∈ Finset.Icc 1 p, (∑ t : ZMod p, if (n : ZMod p) + t ∈ B then w n else 0) = (B.card : ℝ) * w n := by
      intro n _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : ((Finset.univ : Finset (ZMod p)).filter (fun t => (n : ZMod p) + t ∈ B)).card = B.card := by
        refine Finset.card_bij (fun t _ => (n : ZMod p) + t) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro t1 _ t2 _ heq; exact add_left_cancel heq
        · intro b hb; exact ⟨b - (n : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by ring⟩
      exact_mod_cast hcard
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  obtain ⟨t0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) (fun t => ∑ n ∈ A_of t, w n) ⟨0, Finset.mem_univ _⟩
  refine ⟨A_of t0, ?_, ?_⟩
  · intro s hs ⟨a, d, hcard, hmem⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hsub : s ⊆ {a} := by intro x hx; rw [hmem] at hx; obtain ⟨n, _, rfl⟩ := hx; simp
      have hle : s.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
      change ENat.card s ≤ 1 at hle; rwa [hcard] at hle
    · exfalso
      have hAP : ∀ i < k, a + i * d ∈ A_of t0 := fun i hi =>
        Finset.mem_coe.mp (hs (by rw [hmem]; exact ⟨i, by exact_mod_cast hi, by simp⟩))
      have h0I := Finset.mem_Icc.mp (Finset.mem_filter.mp (show a ∈ (Finset.Icc 1 p).filter (fun n : ℕ => (n : ZMod p) + t0 ∈ B) by
        simpa [A_of] using hAP 0 (by omega))).1
      have h1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (show a + d ∈ (Finset.Icc 1 p).filter (fun n : ℕ => (n : ZMod p) + t0 ∈ B) by
        simpa [A_of] using hAP 1 (by omega))).1
      have hd_lt : d < p := by omega
      have hd_ne : (d : ZMod p) ≠ 0 := by
        intro h0
        have hv : ((d : ZMod p)).val = 0 := by rw [h0, ZMod.val_zero]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt] at hv; omega
      let g : Fin k → ZMod p := fun i => ((a : ZMod p) + t0) + (i.val : ℕ) • (d : ZMod p)
      have hginj : Function.Injective g := by
        intro i1 i2 heq
        have h1 : (i1.val : ZMod p) * (d : ZMod p) = (i2.val : ZMod p) * (d : ZMod p) := by
          dsimp [g] at heq; simp only [nsmul_eq_mul] at heq; exact add_left_cancel heq
        haveI : Fact p.Prime := ⟨hp⟩
        have h2 : (i1.val : ZMod p) = (i2.val : ZMod p) := mul_right_cancel₀ hd_ne h1
        have hi1 : i1.val * d < p := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hAP i1.val i1.isLt)).1).2; omega
        have hi2 : i2.val * d < p := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hAP i2.val i2.isLt)).1).2; omega
        have hi1p : i1.val < p := by
          have : i1.val ≤ i1.val * d := Nat.le_mul_of_pos_right _ (by omega); omega
        have hi2p : i2.val < p := by
          have : i2.val ≤ i2.val * d := Nat.le_mul_of_pos_right _ (by omega); omega
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi1p, Nat.mod_eq_of_lt hi2p] at hv
        exact Fin.ext hv
      let sB : Set (ZMod p) := ((Finset.univ.image g : Finset (ZMod p)) : Set (ZMod p))
      have hsB_sub : sB ⊆ (B : Set (ZMod p)) := by
        intro x hx; simp only [sB, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx
        have hmemB := (Finset.mem_filter.mp (hAP i.val i.isLt)).2
        have : g i = ((a + i.val * d : ℕ) : ZMod p) + t0 := by dsimp [g]; simp only [nsmul_eq_mul]; push_cast; ring
        exact Finset.mem_coe.mpr (this ▸ hmemB)
      have hsB_ap : sB.IsAPOfLength k := by
        refine ⟨(a : ZMod p) + t0, (d : ZMod p), ?_, ?_⟩
        · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hginj, Finset.card_fin]
        · ext x; simp only [sB, g, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          exact ⟨fun ⟨y, hy⟩ => ⟨y.val, by exact_mod_cast y.isLt, hy⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, by exact_mod_cast hn⟩, h⟩⟩
      have hle := hB sB hsB_sub hsB_ap
      have : ¬ ((k : ℕ) : ℕ∞) ≤ 1 := by exact_mod_cast (show ¬ k ≤ 1 by omega)
      exact this hle
  · calc (B.card : ℝ) * ∑ n ∈ Finset.Icc 1 p, w n = ∑ t : ZMod p, ∑ n ∈ A_of t, w n := hsum.symm
      _ ≤ ∑ _t : ZMod p, ∑ n ∈ A_of t0, w n := Finset.sum_le_sum fun t _ => hmax t (Finset.mem_univ _)
      _ = (p : ℝ) * ∑ n ∈ A_of t0, w n := by simp [ZMod.card]

-- 7. R9.H1.R2.H2.R1.H1
lemma w6b_r9_h1 (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ j : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc (2 ^ (j / 2)) (2 ^ j) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ≤ 10 * ∑ n ∈ A, (n : ℝ)⁻¹ := by
  filter_upwards [eventually_ge_atTop (10 : ℕ)] with j hj10
  let U := Finset.Icc (2 ^ (j / 2)) (2 ^ j)
  have hUsub : U ⊆ Finset.Icc 1 (2 ^ j) := fun x hx =>
    Finset.mem_Icc.mpr ⟨(Nat.one_le_pow _ 2 (by decide)).trans (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2⟩
  obtain ⟨A, hAsub, hAfree, hAavg⟩ := Erdos142TranslateAvg.icc_avg k (2 ^ j) (Nat.pow_pos (by decide))
    (fun n => if n ∈ U then (n : ℝ)⁻¹ else 0)
  let A' := A ∩ U
  have hA'sub : A' ⊆ U := Finset.inter_subset_right
  have hA'free : (A' : Set ℕ).IsAPOfLengthFree k :=
    fun t ht => hAfree t (ht.trans (Finset.coe_subset.mpr Finset.inter_subset_left))
  have hsum_U : ∑ n ∈ Finset.Icc 1 (2 ^ j), (if n ∈ U then (n : ℝ)⁻¹ else 0) = ∑ n ∈ U, (n : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    congr 1; ext n; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hUsub h, h⟩⟩
  have hsum_A : ∑ n ∈ A, (if n ∈ U then (n : ℝ)⁻¹ else 0) = ∑ n ∈ A', (n : ℝ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [hsum_U, hsum_A] at hAavg
  -- Lower bound ∑ n ∈ U, 1/n >= (j / 2 - 1) * (1/2) >= j / 5 (since j >= 10)!
  -- Dyadic blocks Ioc (2^m) (2^(m+1)) for m in [j/2, j-1]: each block has 2^m terms >= 1/2^(m+1), sum >= 1/2!
  let B := Finset.Ico (j / 2) j
  have hdisj : (B : Set ℕ).PairwiseDisjoint (fun m => Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)) := by
    intro m1 _ m2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro n hn1 hn2
    have h1 := Finset.mem_Ioc.mp hn1; have h2 := Finset.mem_Ioc.mp hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show m1 + 1 ≤ m2 by omega); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show m2 + 1 ≤ m1 by omega); omega
  have hBsub : B.biUnion (fun m => Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)) ⊆ U := by
    intro n hn; obtain ⟨m, hmB, hnm⟩ := Finset.mem_biUnion.mp hn
    have hm := Finset.mem_Ico.mp hmB; have hI := Finset.mem_Ioc.mp hnm
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm.1
    have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show m + 1 ≤ j by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2.trans h2⟩
  have hharm : (j : ℝ) / 5 ≤ ∑ n ∈ U, (n : ℝ)⁻¹ := by
    have hblk : ∀ m ∈ B, (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (n : ℝ)⁻¹ := by
      intro m _
      have hcard : ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card : ℝ) = (2 : ℝ) ^ m := by
        have : (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by rw [Nat.card_Ioc, pow_succ']; omega
        exact_mod_cast this
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ m * ((2 : ℝ) ^ (m + 1))⁻¹ := by rw [pow_succ']; field_simp
        _ = ∑ _n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), ((2 : ℝ) ^ (m + 1))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (n : ℝ)⁻¹ := Finset.sum_le_sum fun n hn => by
              have hI := Finset.mem_Ioc.mp hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hI.1)
              exact inv_anti₀ hn_pos (by exact_mod_cast hI.2)
    have h1 : (B.card : ℝ) * (1 / 2 : ℝ) ≤ ∑ n ∈ U, (n : ℝ)⁻¹ := by
      calc (B.card : ℝ) * (1 / 2 : ℝ) = ∑ _m ∈ B, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ B, ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (n : ℝ)⁻¹ := Finset.sum_le_sum hblk
        _ = ∑ n ∈ B.biUnion (fun m => Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)), (n : ℝ)⁻¹ := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ n ∈ U, (n : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ => by positivity
    have hBcard : (j : ℝ) / 2 ≤ (B.card : ℝ) := by
      have hnat : B.card = j - j / 2 := by dsimp [B]; rw [Nat.card_Ico]
      have : j ≤ 2 * B.card := by omega
      have : (j : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast this
      linarith
    linarith
  refine ⟨A', hA'sub, hA'free, ?_⟩
  have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h1 : (r k (2 ^ j) : ℝ) * ((j : ℝ) / 5) ≤ (2 * (2 : ℝ) ^ j) * ∑ n ∈ A', (n : ℝ)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg (α := ℝ) (r k (2 ^ j)))
    have h2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    rw [h2] at hAavg
    linarith
  have h2 : (2 : ℝ) ^ j * ((j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) ≤ (2 : ℝ) ^ j * (10 * ∑ n ∈ A', (n : ℝ)⁻¹) := by
    have hL : (2 : ℝ) ^ j * ((j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) = (r k (2 ^ j) : ℝ) * (j : ℝ) := by
      field_simp [h2jpos.ne']
    linarith
  exact le_of_mul_le_mul_left h2 h2jpos

end Erdos142Wave6B


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1.H1 := Erdos142Wave6B.w6b_r9_h1
