import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1

-- Step Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1
-- Credit: @ryanchard
-- Bridge: Bunyakovsky gives natDegree ≥ 1 and (via the real limit) eventual positivity of
-- each polynomial; Schinzel residues reduce mod p; prime values beyond every bound give an
-- infinite set.

open Polynomial Filter

namespace OMAAuxSchinzel

lemma eventually_pos (f : ℤ[X]) (hdeg : 1 ≤ f.degree) (hlc : 0 < f.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
  set g : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hgdeg : 0 < g.degree := by
    rw [degree_map_eq_of_injective hinj]
    exact lt_of_lt_of_le (by norm_num) hdeg
  have hglc : 0 ≤ g.leadingCoeff := by
    rw [leadingCoeff_map_of_injective hinj]
    simp only [eq_intCast]
    exact_mod_cast hlc.le
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg g hgdeg hglc).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [Function.comp, g, eval_map, eval₂_at_natCast] at hn
  simp only [eq_intCast, Int.cast_pos] at hn
  exact hn

lemma reduce_residue (f : ℤ[X]) (p n : ℕ) (_hp : 0 < p)
    (h : ¬ (p : ℤ) ∣ f.eval (n : ℤ)) : ¬ (p : ℤ) ∣ f.eval ((n % p : ℕ) : ℤ) := by
  intro hr
  apply h
  have hdm : (p : ℤ) * ((n / p : ℕ) : ℤ) + ((n % p : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.div_add_mod n p
  have hpd : (p : ℤ) ∣ (n : ℤ) - ((n % p : ℕ) : ℤ) := ⟨((n / p : ℕ) : ℤ), by linarith⟩
  have hsub := Polynomial.sub_dvd_eval_sub (n : ℤ) ((n % p : ℕ) : ℤ) f
  have h2 := dvd_trans hpd hsub
  have h3 := dvd_add h2 hr
  simpa using h3

end OMAAuxSchinzel

open OMAAuxSchinzel

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h fs hB hS hcard
  have hfs : ∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    obtain ⟨hd, hi, hl⟩ := hB f hf
    refine ⟨?_, hi, hl⟩
    have : 0 < f.degree := lt_of_lt_of_le (by norm_num) hd
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr this
  have hS' : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
    intro p hp
    obtain ⟨n, hn⟩ := hS p hp
    exact ⟨n % p, Nat.mod_lt _ hp.pos, fun f hf => reduce_residue f p n hp.pos (hn f hf)⟩
  have hM : ∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
    have hev : ∀ᶠ n : ℕ in atTop, ∀ f ∈ fs, 0 < f.eval (n : ℤ) :=
      (Filter.eventually_all_finset fs).2 fun f hf => eventually_pos f (hB f hf).1 (hB f hf).2.2
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
    exact ⟨M, fun f hf n hn => hM n hn f hf⟩
  have hmain := h fs hfs hS' hcard hM
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hp⟩ := hmain (a + 1)
  refine ⟨n, ?_, by omega⟩
  intro f hf
  obtain ⟨p, hpp, he⟩ := hp f hf
  rw [he, Int.natAbs_natCast]
  exact hpp
