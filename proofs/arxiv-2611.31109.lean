import OMAStatements.S_arxiv_2611_31109

open OMA.S_arxiv_2611_31109

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31109.main := by
  intro R _ _
  let c := ringChar R
  have hc : (c : R) = 0 := (ringChar.spec R c).mpr (dvd_refl c)
  have hposGroups : 0 < c → AllSubmonoidsAreGroups R := by
    intro h M x hx
    have hn : c • x = 0 := by rw [nsmul_eq_mul, hc, zero_mul]
    have hpred : (c - 1) • x = -x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul, show c - 1 + 1 = c by omega, hn]
    rw [← hpred]
    exact M.nsmul_mem hx _
  have hmem (n : ℕ) : (n : R) ∈ generatedOne R := by
    exact AddSubmonoid.mem_closure_singleton.mpr ⟨n, by simp⟩
  have hgroupsPos : AllSubmonoidsAreGroups R → 0 < c := by
    intro h
    have hm := h (generatedOne R) 1 (by simpa using hmem 1)
    obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.mp hm
    have hcast : ((n + 1 : ℕ) : R) = 0 := by
      simp only [nsmul_one] at hn
      rw [Nat.cast_add, Nat.cast_one, hn, neg_add_cancel]
    have hd := (ringChar.spec R (n + 1)).mp hcast
    exact Nat.pos_of_ne_zero fun hz => by simp [c, hz] at hd
  refine ⟨⟨hposGroups, hgroupsPos⟩, ?_⟩
  constructor
  · intro h
    let S := generatedOne R
    have memFinite : Finite S := by
      apply Finite.of_surjective (fun n : Fin c => (⟨(n.val : R), hmem n.val⟩ : S))
      intro ⟨x, hx⟩
      obtain ⟨j, hj⟩ := AddSubmonoid.mem_closure_singleton.mp hx
      refine ⟨⟨j % c, Nat.mod_lt _ h⟩, Subtype.ext ?_⟩
      change ((j % c : ℕ) : R) = x
      rw [← hj, nsmul_one]
      have hmod : j % c + c * (j / c) = j := Nat.mod_add_div _ _
      have hcast := congrArg (fun n : ℕ => (n : R)) hmod
      push_cast at hcast
      simpa [hc] using hcast
    apply Finite.of_injective (fun M : {M : AddSubmonoid R // M ≤ S} =>
      {s : S | (s.val : R) ∈ M.val})
    intro M N hMN
    apply Subtype.ext
    ext x
    constructor
    · intro hmx
      let y : S := ⟨x, M.property hmx⟩
      exact (Set.ext_iff.mp hMN y).mp hmx
    · intro hnx
      let y : S := ⟨x, N.property hnx⟩
      exact (Set.ext_iff.mp hMN y).mpr hnx
  · intro hfin
    by_contra! hzero
    have hz : ringChar R = 0 := Nat.eq_zero_of_le_zero hzero
    let : CharP R 0 := hz ▸ ringChar.charP R
    let : CharZero R := CharP.charP_to_charZero R
    let S := generatedOne R
    let f (n : ℕ) : {M : AddSubmonoid R // M ≤ S} :=
      ⟨AddSubmonoid.closure {((n + 1 : ℕ) : R)}, AddSubmonoid.closure_le.mpr (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hmem (n + 1))⟩
    have hf : Function.Injective f := by
      intro m n hmn
      have divides (a b : ℕ) (h : f a = f b) : b + 1 ∣ a + 1 := by
        have hx : ((a + 1 : ℕ) : R) ∈ (f a).val :=
          AddSubmonoid.subset_closure (Set.mem_singleton _)
        rw [h] at hx
        obtain ⟨k, hk⟩ := AddSubmonoid.mem_closure_singleton.mp hx
        simp only [nsmul_eq_mul] at hk
        have heq : k * (b + 1) = a + 1 := by exact_mod_cast hk
        exact ⟨k, heq.symm.trans (mul_comm k (b + 1))⟩
      have heq := Nat.dvd_antisymm (divides n m hmn.symm) (divides m n hmn)
      omega
    have : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ