import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1

/-!
Proof of `OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine (Set.finite_lt_nat K).subset ?_
  rintro k ⟨n, hnk, hd, hC⟩
  by_contra hk
  change ¬ k < K at hk
  have hKk : K ≤ k := by omega
  have h3 : (n + 1 - k) ^ 3 ≤ Nat.factorial k :=
    (Nat.pow_le_pow_right (by omega) hd).trans
      (OMA.R_Erdos1093_erdos_1093_parts_ii_R1.pow_deficiency_le hnk hC)
  let S : Finset ℕ := (Finset.range k).filter (fun i => n - i ∈ Nat.smoothNumbers (k + 1))
  have hcard : 2 < S.card := hd
  let e := S.orderEmbOfFin rfl
  let i₁ := e ⟨0, by omega⟩
  let i₂ := e ⟨1, by omega⟩
  let i₃ := e ⟨2, by omega⟩
  have hi₁₂ : i₁ < i₂ := e.strictMono (Fin.mk_lt_mk.2 (by decide))
  have hi₂₃ : i₂ < i₃ := e.strictMono (Fin.mk_lt_mk.2 (by decide))
  have hi₁S : i₁ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩
  have hi₂S : i₂ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨1, by omega⟩
  have hi₃S : i₃ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨2, by omega⟩
  have hi₃k : i₃ < k := Finset.mem_range.1 (Finset.mem_filter.1 hi₃S).1
  have hsmooth : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ k := by
    intro i hi p hp hdiv
    have hlt := (Nat.mem_smoothNumbers'.1 (Finset.mem_filter.1 hi).2) p hp hdiv
    omega
  exact hK k hKk n hnk h3 hC i₁ i₂ i₃ hi₁₂ hi₂₃ hi₃k
    ⟨hsmooth i₁ hi₁S, hsmooth i₂ hi₂S, hsmooth i₃ hi₃S⟩
