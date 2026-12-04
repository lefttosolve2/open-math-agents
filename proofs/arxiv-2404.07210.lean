import OMAStatements.S_arxiv_2404_07210

/-!
Full largest-coefficient layer tail estimate.
Source: A.P.Solodov and V.N.Temlyakov, Sampling recovery on function classes with a structural condition, Math.Notes117(4)(2025)603-616, https://doi.org/10.1134/S0001434625030265; Russian original Mat.Zametki117(4)(2025)543-560, https://doi.org/10.4213/mzm14420. Refereed journal article. Preprint https://arxiv.org/abs/2404.07210 lists V.Temlyakov alone; final coauthorship verified from primary journal metadata. Estimate5.3 in the preprint proof ofTheorem5.1.
The source truncation estimate is credited. The generic finite-set/rpow proof and
all Lean are authored here; no external target Lean proof or merged code is used.
This is the coefficient estimate, not the complete sampling-recovery theorem.
-/

namespace OwnTruncation
open OMA.S_arxiv_2404_07210
open Finset

lemma tail_bound {ι : Type*} [DecidableEq ι] (layer kept : Finset ι)
    (x : ι → ℝ) (v : ℕ) (β B : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hB : 0 < B)
    (hx : ∀ i ∈ layer, 0 ≤ x i) (hsub : kept ⊆ layer)
    (hcard : kept.card=min v layer.card)
    (hsort : ∀ i ∈ layer\kept, ∀ k ∈ kept, x i ≤ x k)
    (hmass : (∑ i ∈ layer,(x i)^β) ≤ B^β) :
    (∑ i ∈ layer\kept,x i) ≤ ((v : ℝ)+1)^(1-1/β)*B := by
  classical
  let N : ℝ := (v : ℝ)+1
  have hN : 0 < N := by dsimp [N];positivity
  let T := N^(-1/β)*B
  have hT : 0 < T := mul_pos (Real.rpow_pos_of_pos hN _) hB
  by_cases hne : (layer\kept).Nonempty
  · obtain ⟨i0,hi0⟩ := hne
    have hproper : kept ⊂ layer := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub,?_⟩
      intro he
      simpa [he] using hi0
    have hclt := Finset.card_lt_card hproper
    have hcv : kept.card=v := by omega
    have hTpow : T^β=B^β/N := by
      dsimp [T]
      rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) hB.le,←Real.rpow_mul hN.le]
      have he : (-1/β)*β=(-1 : ℝ) := by field_simp
      rw [he,Real.rpow_neg_one]
      ring
    have hbound (i : ι) (hi : i ∈ layer\kept) : x i ≤ T := by
      obtain ⟨hil,hik⟩ := Finset.mem_sdiff.mp hi
      have hkept : (kept.card : ℝ)*(x i)^β ≤ ∑ k ∈ kept,(x k)^β := by
        simpa using (Finset.sum_le_sum (s:=kept) (f:=fun _ => (x i)^β)
          (g:=fun k => (x k)^β) (fun k hk =>
            Real.rpow_le_rpow (hx i hil) (hsort i hi k hk) hβ.le))
      have hbig : (x i)^β+(∑ k ∈ kept,(x k)^β) ≤ ∑ k ∈ layer,(x k)^β := by
        have hsi : insert i kept ⊆ layer := Finset.insert_subset hil hsub
        simpa only [Finset.sum_insert hik] using
          (Finset.sum_le_sum_of_subset_of_nonneg hsi
            (fun k hk _ => Real.rpow_nonneg (hx k hk) β))
      rw [hcv] at hkept
      have hlocal : N*(x i)^β ≤ B^β := by dsimp [N];nlinarith
      have hxpow : (x i)^β ≤ T^β := by
        rw [hTpow]
        exact (le_div_iff₀ hN).mpr (by nlinarith)
      exact (Real.rpow_le_rpow_iff (hx i hil) hT.le hβ).mp hxpow
    have htail : (∑ i ∈ layer\kept,(x i)^β) ≤ B^β :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i hi _ => Real.rpow_nonneg (hx i hi) β)) hmass
    calc
      (∑ i ∈ layer\kept,x i) ≤ ∑ i ∈ layer\kept,T^(1-β)*(x i)^β := by
        apply Finset.sum_le_sum
        intro i hi
        have hxi := hx i (Finset.mem_sdiff.mp hi).1
        have hq : 0 ≤ 1-β := sub_nonneg.mpr hβ1
        have hpow : (x i)^(1-β)*(x i)^β=x i := by
          rw [←Real.rpow_add_of_nonneg hxi hq hβ.le]
          norm_num
        calc
          x i=(x i)^(1-β)*(x i)^β := hpow.symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hxi (hbound i hi) hq) (Real.rpow_nonneg hxi β)
      _ = T^(1-β)*(∑ i ∈ layer\kept,(x i)^β) := (Finset.mul_sum ..).symm
      _ ≤ T^(1-β)*B^β := mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hT.le _)
      _ = N^(1-1/β)*B := by
        dsimp [T]
        rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) hB.le,←Real.rpow_mul hN.le]
        have he : (-1/β)*(1-β)=1-1/β := by field_simp;ring
        rw [he,mul_assoc,←Real.rpow_add hB]
        norm_num
  · have he : layer\kept=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,Finset.sum_empty]
    exact le_of_lt (mul_pos (Real.rpow_pos_of_pos hN _) hB)

lemma own_root : type_of% @OMA.S_arxiv_2404_07210.main := by
  intro ι _ layer kept c v j d a b β hd ha hβ hβ1 hsub hcard hsort hmass
  have hJ : 0 < ((max j 1 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right j 1))
  have hB : 0 < OMA.S_arxiv_2404_07210.layerBound a b d j := by
    unfold OMA.S_arxiv_2404_07210.layerBound
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hJ _)
  exact tail_bound layer kept (fun i => ‖c i‖) v β (OMA.S_arxiv_2404_07210.layerBound a b d j)
    hβ hβ1 hB (fun i _ => norm_nonneg _) hsub hcard hsort hmass

end OwnTruncation

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07210.main := OwnTruncation.own_root
