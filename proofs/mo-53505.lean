import OMAStatements.S_mo_53505

open OMA.S_mo_53505

theorem OMA.solution : type_of% @OMA.S_mo_53505.main := by
  classical
  have charac (H : Submodule (ZMod 2) Sequence) :
      (Disjoint H finiteSupport ∧
        ∀ K : Submodule (ZMod 2) Sequence, H ≤ K → Disjoint K finiteSupport → K = H) ↔
        IsCompl H finiteSupport := by
    constructor
    · rintro ⟨hd, hmax⟩
      obtain ⟨C, hC⟩ := (H ⊔ finiteSupport).exists_isCompl
      have hdis : Disjoint (H ⊔ C) finiteSupport := by
        rw [Submodule.disjoint_def]
        intro x hx hf
        obtain ⟨h, hh, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
        have hc' : c ∈ H ⊔ finiteSupport := by
          have es : h + c - h = c := by abel
          rw [← es]
          exact (H ⊔ finiteSupport).sub_mem (Submodule.mem_sup_right hf) (Submodule.mem_sup_left hh)
        have he := Submodule.disjoint_def.mp hC.disjoint c hc' hc
        simp [he] at hf ⊢
        exact Submodule.disjoint_def.mp hd h hh hf
      have hCH : C ≤ H := (show C ≤ H ⊔ C from le_sup_right).trans (hmax _ le_sup_left hdis).le
      have hCbot : C = ⊥ := disjoint_self.mp (hC.disjoint.mono_left (hCH.trans le_sup_left))
      exact ⟨hd, by simpa [hCbot, codisjoint_iff] using hC.codisjoint⟩
    · intro hc
      refine ⟨hc.disjoint, fun K hHK hk => le_antisymm ?_ hHK⟩
      intro x hx
      obtain ⟨h, f, hh, hf, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
      have hfK : f ∈ K := by
        have es : h + f - h = f := by abel
        rw [← es]
        exact K.sub_mem hx (hHK hh)
      have he := Submodule.disjoint_def.mp hk f hfK hf
      simpa [he] using hh
  have hd : Disjoint periodic finiteSupport := by
    rw [Submodule.disjoint_def]
    rintro f ⟨p, hp, hper⟩ ⟨s, rfl⟩
    funext n
    let k := s.support.sup id + 1
    have hlarge : s.support.sup id < n + k * p := by
      have hkp := Nat.le_mul_of_pos_right k hp
      omega
    have hn : n + k * p ∉ s.support := by
      intro hm
      exact (not_le_of_gt hlarge) (Finset.le_sup (f := id) hm)
    have hzero : s (n + k * p) = 0 := Finsupp.notMem_support_iff.mp hn
    have e : s (n + k * p) = s n := by
      simpa only [nsmul_eq_mul, Nat.cast_id, Finsupp.lcoeFun_apply] using hper.nsmul k n
    exact e.symm.trans hzero
  refine ⟨charac, hd, ?_⟩
  by_contra! hn
  have hmax : ∀ K : Submodule (ZMod 2) Sequence,
      periodic ≤ K → Disjoint K finiteSupport → K = periodic := by
    intro K hle hK
    by_contra hne
    exact hn K (lt_of_le_of_ne hle (Ne.symm hne)) hK
  have hc := (charac periodic).mp ⟨hd, hmax⟩
  let enumerate : (Σ p : ℕ, Fin p → ZMod 2) → Sequence := fun t n =>
    if hn : n % t.1 < t.1 then t.2 ⟨n % t.1, hn⟩ else 0
  have hperiod : (periodic : Set Sequence) ⊆ Set.range enumerate := by
    intro f hf
    obtain ⟨p, hp, hper⟩ := hf
    refine ⟨⟨p, fun i => f i.val⟩, ?_⟩
    funext n
    simp only [enumerate, dif_pos (Nat.mod_lt n hp)]
    have he := hper.nsmul (n / p) (n % p)
    rw [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, Nat.mod_add_div] at he
    exact he.symm
  let E : (Σ p : ℕ, Fin p → ZMod 2) × (ℕ →₀ ZMod 2) → Sequence :=
    fun t => enumerate t.1 + t.2
  have hsurj : Function.Surjective E := by
    intro x
    obtain ⟨h, f, hh, hf, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
    obtain ⟨a, rfl⟩ := hperiod hh
    obtain ⟨b, rfl⟩ := hf
    exact ⟨(a, b), rfl⟩
  have : Countable Sequence := hsurj.countable
  have hnot : Uncountable Sequence := by
    rw [uncountable_iff_forall_not_surjective]
    intro F hF
    let g : Sequence := fun n => if F n n = 0 then 1 else 0
    obtain ⟨n, he⟩ := hF g
    have h := congrFun he n
    by_cases hn : F n n = 0
    · simp [g, hn] at h
    · simp [g, hn] at h
  exact (not_countable_iff.mpr hnot) this
