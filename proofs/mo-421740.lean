import OMAStatements.S_mo_421740

open OMA.S_mo_421740

namespace OMA.Mo421740

abbrev R := TrivSqZeroExt ℚ (ℕ → ℚ)

def vectorSpace (I : Ideal R) : Submodule ℚ R :=
  Submodule.restrictScalars ℚ I

lemma fst_eq_zero {I : Ideal R} (hI : I ≠ ⊤) {x : R} (hx : x ∈ I) :
    x.fst = 0 := by
  by_contra h
  exact hI (I.eq_top_of_isUnit_mem hx (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)))

lemma mul_eq_scalar (a x : R) (hx : x.fst = 0) : a * x = a.fst • x := by
  rw [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_mul]
  · simp [TrivSqZeroExt.snd_mul, hx]

lemma finite_of_proper_fg (I : Ideal R) (hI : I ≠ ⊤) (hf : I.FG) :
    FiniteDimensional ℚ (vectorSpace I) := by
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp hf
  let P : Submodule ℚ R := Submodule.span ℚ S
  have hP : P ≤ vectorSpace I := by
    apply Submodule.span_le.mpr
    rw [← hspan]
    exact Submodule.subset_span
  let J : Ideal R :=
    { carrier := P
      zero_mem' := P.zero_mem
      add_mem' := fun hx hy => P.add_mem hx hy
      smul_mem' := fun a x hx => by
        change a * x ∈ P
        rw [mul_eq_scalar a x (fst_eq_zero hI (hP hx))]
        exact P.smul_mem _ hx }
  have hIJ : I ≤ J := by
    rw [← hspan]
    exact Submodule.span_le.mpr (Submodule.subset_span (R := ℚ))
  have heq : P = vectorSpace I := le_antisymm hP hIJ
  rw [← heq]
  exact FiniteDimensional.span_of_finite ℚ hS

lemma fg_stabilizes (I : ℕ → Ideal R) (hI : Antitone I) (hf : ∀ n, (I n).FG) :
    ∃ n, ∀ m ≥ n, I m = I n := by
  classical
  by_cases h : ∃ n, I n ≠ ⊤
  · obtain ⟨n, hn⟩ := h
    let d (i : ℕ) := Module.finrank ℚ (vectorSpace (I i))
    have hex : ∃ k, ∃ i, n ≤ i ∧ d i = k := ⟨d n, n, le_rfl, rfl⟩
    obtain ⟨i, hni, hi⟩ := Nat.find_spec hex
    refine ⟨i, ?_⟩
    intro m him
    have : FiniteDimensional ℚ (vectorSpace (I i)) :=
      finite_of_proper_fg (I i) (fun ht => hn (top_le_iff.mp (ht ▸ hI hni))) (hf i)
    have hdim : d i ≤ d m := by
      rw [hi]
      exact Nat.find_min' hex ⟨m, hni.trans him, rfl⟩
    have heq : vectorSpace (I m) = vectorSpace (I i) :=
      Submodule.eq_of_le_of_finrank_le (hI him) hdim
    apply le_antisymm (hI him)
    intro x hx
    change x ∈ vectorSpace (I i) at hx
    change x ∈ vectorSpace (I m)
    rwa [heq]
  · push Not at h
    exact ⟨0, fun m _ => (h m).trans (h 0).symm⟩

def tail (n : ℕ) : Ideal R where
  carrier := {x | x.fst = 0 ∧ ∀ k < n, x.snd k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.fst = 0 ∧ _ at hx
    change y.fst = 0 ∧ _ at hy
    exact ⟨by simp [hx.1, hy.1], fun k hk => by simp [hx.2 k hk, hy.2 k hk]⟩
  smul_mem' := by
    intro a x hx
    change x.fst = 0 ∧ _ at hx
    change (a * x).fst = 0 ∧ ∀ k < n, (a * x).snd k = 0
    exact ⟨by simp [hx.1], fun k hk => by simp [TrivSqZeroExt.snd_mul, hx.1, hx.2 k hk]⟩

lemma tail_antitone : Antitone tail := by
  intro i j hij x hx
  exact ⟨hx.1, fun k hk => hx.2 k (hk.trans_le hij)⟩

lemma tail_ne (n : ℕ) : tail n ≠ tail (n + 1) := by
  intro heq
  let x : R := TrivSqZeroExt.inr (fun k => if k = n then 1 else 0)
  have hx : x ∈ tail n := by
    exact ⟨rfl, fun k hk => by simp [x, ne_of_lt hk]⟩
  rw [heq] at hx
  have hz := hx.2 n (Nat.lt_succ_self n)
  simp [x] at hz

lemma not_artinian : ¬ IsArtinianRing R := by
  intro h
  let f : ℕ →o (Submodule R R)ᵒᵈ := ⟨tail, tail_antitone⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  exact tail_ne n (hn (n + 1) (Nat.le_succ n))

end OMA.Mo421740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421740.main) := by
  intro h
  exact OMA.Mo421740.not_artinian (h OMA.Mo421740.R OMA.Mo421740.fg_stabilizes)
