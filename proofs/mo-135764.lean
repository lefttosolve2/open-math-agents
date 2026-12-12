import OMAStatements.S_mo_135764
import Mathlib

-- Credit: @treybeathard-jpg

namespace LocalLogDeRham135764

open OMA.S_mo_135764

variable {n : ℕ}

private theorem sign_insert {S : Finset (Fin (n + 1))} {i : Fin (n + 1)}
    (hi : i ∉ S) (j : Fin (n + 1)) :
    wedgeSign (insert i S) j = if i < j then -wedgeSign S j else wedgeSign S j := by
  classical
  have hfilter : i ∉ S.filter (fun a => a < j) := fun h => hi (Finset.mem_filter.mp h).1
  by_cases hij : i < j <;>
    simp [wedgeSign, Finset.filter_insert, hij, Finset.card_insert_of_notMem hfilter, pow_succ]

private theorem sign_mul_self (S : Finset (Fin (n+1))) (i : Fin (n+1)) :
    wedgeSign S i * wedgeSign S i = 1 := by
  simp [wedgeSign, ← mul_pow]

private theorem norm_sign (S : Finset (Fin (n+1))) (i : Fin (n+1)) :
    ‖wedgeSign S i‖ = 1 := by
  simp [wedgeSign]

private theorem sign_erase_self {S : Finset (Fin (n+1))} {i : Fin (n+1)} (hi : i ∈ S) :
    wedgeSign (S.erase i) i = wedgeSign S i := by
  have h := sign_insert (Finset.notMem_erase i S) i
  rw [Finset.insert_erase hi] at h
  simpa using h.symm

private theorem sign_swap {S : Finset (Fin (n+1))} {i j : Fin (n+1)}
    (hi : i ∉ S) (hj : j ∈ S) :
    wedgeSign S j * wedgeSign (S.erase j) i =
      -(wedgeSign S i * wedgeSign (insert i S) j) := by
  have he := sign_insert (Finset.notMem_erase j S) i
  rw [Finset.insert_erase hj] at he
  have hjne : j ≠ i := fun h => hi (h ▸ hj)
  rcases lt_or_gt_of_ne hjne with hjlt | hilt
  · simp [sign_insert hi, not_lt_of_ge hjlt.le, hjlt] at he ⊢
    rw [he]
    ring
  · simp [sign_insert hi, hilt, not_lt_of_ge hilt.le] at he ⊢
    rw [he]
    ring

private theorem sign_erase_swap {S : Finset (Fin (n+1))} {i j : Fin (n+1)}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    wedgeSign S i * wedgeSign (S.erase i) j =
      -(wedgeSign S j * wedgeSign (S.erase j) i) := by
  have hins := sign_insert (Finset.notMem_erase i S) j
  have hjns := sign_insert (Finset.notMem_erase j S) i
  rw [Finset.insert_erase hi] at hins
  rw [Finset.insert_erase hj] at hjns
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [hlt, not_lt_of_ge hlt.le] at hins hjns
    rw [hins, hjns]
    ring
  · simp [hgt, not_lt_of_ge hgt.le] at hins hjns
    rw [hins, hjns]
    ring

private theorem exterior_square (f : FormCoeffs n) : exteriorD (exteriorD f) = 0 := by
  classical
  funext w S
  let term (i j : Fin (n+1)) : ℂ :=
    if i = j then 0 else
      wedgeSign S i * (w i : ℂ) * (wedgeSign (S.erase i) j * (w j : ℂ) * f w ((S.erase i).erase j))
  have hswap (i j : Fin (n+1)) (hi : i ∈ S) (hj : j ∈ S) : term i j = -term j i := by
    by_cases h : i = j
    · subst j
      simp [term]
    · simp only [term, if_neg h, if_neg (Ne.symm h)]
      have herase : (S.erase i).erase j = (S.erase j).erase i := by
        ext a
        simp [and_left_comm]
      rw [herase]
      calc
        _ = (wedgeSign S i * wedgeSign (S.erase i) j) *
            ((w i : ℂ) * (w j : ℂ) * f w ((S.erase j).erase i)) := by ring
        _ = _ := by rw [sign_erase_swap hi hj h]; ring
  have hterm : exteriorD (exteriorD f) w S = ∑ i ∈ S, ∑ j ∈ S, term i j := by
    unfold exteriorD
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    have hzero : term i i = 0 := by simp [term]
    rw [← Finset.sum_erase_add S (term i) hi, hzero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [term, if_neg (Finset.mem_erase.mp hj).1.symm]
  rw [hterm]
  change (∑ i ∈ S, ∑ j ∈ S, term i j) = 0
  have hneg : (∑ i ∈ S, ∑ j ∈ S, term i j) = -(∑ i ∈ S, ∑ j ∈ S, term i j) := by
    rw [← Finset.sum_neg_distrib]
    calc
      (∑ i ∈ S, ∑ j ∈ S, term i j) = ∑ i ∈ S, ∑ j ∈ S, -term j i := by
        exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hswap i j hi hj
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  linear_combination (1 / 2 : ℂ) * hneg

private noncomputable def contract (w : MultiIndex n) (i : Fin (n+1))
    (f : Finset (Fin (n+1)) → ℂ) (S : Finset (Fin (n+1))) : ℂ :=
  if i ∈ S then 0 else wedgeSign S i * f (insert i S) / (w i : ℂ)

private theorem contraction_eq {f : FormCoeffs n} (hclosed : exteriorD f = 0)
    (w : MultiIndex n) {i : Fin (n+1)} (hi : 0 < w i) (S : Finset (Fin (n+1))) :
    (∑ j ∈ S, wedgeSign S j * (w j : ℂ) * contract w i (f w) (S.erase j)) = f w S := by
  classical
  have hc : (w i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  by_cases hmem : i ∈ S
  · rw [Finset.sum_eq_single i]
    · rw [contract, if_neg (Finset.notMem_erase i S), Finset.insert_erase hmem, sign_erase_self hmem]
      calc
        _ = (wedgeSign S i * wedgeSign S i) * f w S := by field_simp
        _ = _ := by rw [sign_mul_self, one_mul]
    · intro j _ hji
      simp [contract, Finset.mem_erase, hji.symm, hmem]
    · exact fun h => (h hmem).elim
  · have hzero := congrFun (congrFun hclosed w) (insert i S)
    change (∑ j ∈ insert i S, wedgeSign (insert i S) j * (w j : ℂ) *
      f w ((insert i S).erase j)) = 0 at hzero
    rw [Finset.sum_insert hmem, Finset.erase_insert hmem, sign_insert hmem i, if_neg (lt_irrefl i)] at hzero
    let csum := ∑ j ∈ S, wedgeSign (insert i S) j * (w j : ℂ) * f w ((insert i S).erase j)
    have hcsum : csum = -(wedgeSign S i * (w i : ℂ) * f w S) := by
      exact eq_neg_of_add_eq_zero_right hzero
    calc
      _ = -(wedgeSign S i) / (w i : ℂ) * csum := by
        unfold csum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hmem (h ▸ hj)
        have he : i ∉ S.erase j := fun h => hmem (Finset.mem_of_mem_erase h)
        rw [contract, if_neg he, Finset.erase_insert_of_ne hji.symm]
        calc
          _ = (wedgeSign S j * wedgeSign (S.erase j) i) *
              ((w j : ℂ) * f w (insert i (S.erase j)) / (w i : ℂ)) := by ring
          _ = _ := by rw [sign_swap hmem hj]; ring
      _ = f w S := by
        rw [hcsum]
        calc
          _ = (wedgeSign S i * wedgeSign S i) * f w S := by field_simp
          _ = _ := by rw [sign_mul_self, one_mul]

private noncomputable def primitive (f : FormCoeffs n) : FormCoeffs n :=
  fun w => if hw : ∃ i, 0 < w i then contract w hw.choose (f w) else 0

private theorem norm_primitive_le (f : FormCoeffs n) (w : MultiIndex n) (S : Finset (Fin (n+1))) :
    ‖primitive f w S‖ ≤ ∑ i, ‖f w (insert i S)‖ := by
  classical
  unfold primitive
  split
  · rename_i hw
    unfold contract
    split
    · simp only [norm_zero]
      positivity
    · have hcoe : (1 : ℝ) ≤ w hw.choose := by exact_mod_cast (Nat.succ_le_of_lt hw.choose_spec)
      rw [norm_div, norm_mul, norm_sign, one_mul, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) hcoe).trans
        (Finset.single_le_sum (fun i _ => norm_nonneg (f w (insert i S))) (Finset.mem_univ hw.choose))
  · simp only [Pi.zero_apply, norm_zero]
    positivity

private theorem primitive_form {f : FormCoeffs n} {k : ℕ} (hk : 2 ≤ k) (hf : IsLogForm k f) :
    IsLogForm (k-1) (primitive f) := by
  classical
  obtain ⟨hsup, r, hr, hsum⟩ := hf
  refine ⟨?_, r, hr, ?_⟩
  · intro w S hn
    unfold primitive at hn
    split at hn
    · rename_i hw
      unfold contract at hn
      split at hn
      · contradiction
      · rename_i hi
        have hfs : f w (insert hw.choose S) ≠ 0 := fun h => hn (by simp [h])
        obtain ⟨hc, hreg⟩ := hsup _ _ hfs
        rw [Finset.card_insert_of_notMem hi] at hc
        exact ⟨by omega, fun j hj => hreg j (Finset.mem_insert.mpr (Or.inr hj))⟩
    · exact (hn rfl).elim
  · intro S
    have hb : Summable (fun w : MultiIndex n =>
        ∑ i : Fin (n+1), ‖f w (insert i S)‖ * r ^ (∑ j, w j)) :=
      summable_sum fun i _ => hsum (insert i S)
    apply hb.of_nonneg_of_le (fun w => by positivity)
    intro w
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_primitive_le f w S) (by positivity)

private theorem primitive_deriv {f : FormCoeffs n} {k : ℕ} (hk : 2 ≤ k)
    (hf : IsLogForm k f) (hclosed : exteriorD f = 0) : exteriorD (primitive f) = f := by
  classical
  funext w S
  unfold exteriorD primitive
  by_cases hw : ∃ i, 0 < w i
  · simp only [dif_pos hw]
    exact contraction_eq hclosed w hw.choose_spec S
  · have hzero (j : Fin (n+1)) : w j = 0 := Nat.eq_zero_of_not_pos fun h => hw ⟨j, h⟩
    have hfzero : f w S = 0 := by
      by_contra hval
      obtain ⟨hc, hs⟩ := hf.1 w S hval
      have hsub : S ⊆ {0} := by
        intro i hi
        simpa [hzero] using hs i hi
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    simp [hzero, hfzero]

end LocalLogDeRham135764

open OMA.S_mo_135764 LocalLogDeRham135764

theorem OMA.solution : type_of% @OMA.S_mo_135764.main := by
  intro n k hk f hf
  constructor
  · intro hclosed
    exact ⟨primitive f, primitive_form hk hf, primitive_deriv hk hf hclosed⟩
  · rintro ⟨g, _, rfl⟩
    exact exterior_square g
