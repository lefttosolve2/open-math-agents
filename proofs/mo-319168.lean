import OMAStatements.S_mo_319168

open OMA.S_mo_319168
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  intro n k d _
  classical
  let W := Fin d → Bool
  let U := {t : Finset (Fin n) // t.card = k + 1}
  let A := {a : Fin n → W // ∃ w : W,
    k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card}
  have cert (a : A) : ∃ p : W × U, ∀ i ∈ p.2.val, a.val i = p.1 := by
    obtain ⟨w, hw⟩ := a.property
    obtain ⟨t, hsub, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hw)
    exact ⟨(w, ⟨t, hc⟩), fun i hi => (Finset.mem_filter.mp (hsub hi)).2⟩
  choose chosen hchosen using cert
  let F (p : W × U) := {i : Fin n // i ∉ p.2.val} → W
  let encode (a : A) : Σ p : W × U, F p :=
    ⟨chosen a, fun i => a.val i.val⟩
  have hinj : Function.Injective encode := by
    intro a b eq
    have hp : chosen a = chosen b := congrArg Sigma.fst eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ (chosen a).2.val
    · exact (hchosen a i hi).trans (hp ▸ (hchosen b i (hp ▸ hi)).symm)
    · let val (z : Σ p : W × U, F p) : W :=
        if hz : i ∈ z.1.2.val then z.1.1 else z.2 ⟨i, hz⟩
      have hv := congrArg val eq
      have hj : i ∉ (chosen b).2.val := hp ▸ hi
      simpa [val, encode, hi, hj] using hv
  let _ : Fintype A := Fintype.ofFinite _
  let _ : Fintype (W × U) := Fintype.ofFinite _
  let _ (p : W × U) : Fintype (F p) := Fintype.ofFinite _
  have hw : Fintype.card W = 2 ^ d := by simp [W]
  have hU : Nat.card U = n.choose (k + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
  have hbase : Fintype.card (W × U) = 2 ^ d * n.choose (k + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, hU, Nat.card_eq_fintype_card, hw]
  have hF (p : W × U) : Fintype.card (F p) = (2 ^ d) ^ (n - (k + 1)) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ({i : Fin n // i ∉ p.2.val} → W) = _
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := W), hw,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [show Fintype.card {i : Fin n // i ∈ p.2.val} = k + 1 from
      (Fintype.card_coe p.2.val).trans p.2.property, Fintype.card_fin]
  change Nat.card A ≤ _
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Σ p : W × U, F p) := Fintype.card_le_of_injective encode hinj
    _ = _ := by rw [Fintype.card_sigma]; simp [hF, hbase]
