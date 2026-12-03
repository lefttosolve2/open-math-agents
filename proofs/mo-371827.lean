import OMAStatements.S_mo_371827

namespace OMA.S_mo_371827

universe u v w

/-- In a compact space with a dense ground image, an independent sequence exists at some
real thresholds exactly when all finite patterns are realized in the ground image at some
fixed rational thresholds. -/
private theorem shatters_iff_finite {X Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (e : X → Y) (he : DenseRange e) (f : ℕ → Y → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∃ r s : ℝ, r < s ∧ Shatters f r s) ↔
      ∃ r s : ℚ, r < s ∧
        ∀ n : ℕ, Shatters (fun (i : Fin n) x => f i (e x)) r s := by
  classical
  constructor
  · rintro ⟨r, s, hrs, hall⟩
    obtain ⟨r', hrr', hr's⟩ := exists_rat_btwn hrs
    obtain ⟨s', hr's', hs's⟩ := exists_rat_btwn hr's
    refine ⟨r', s', by exact_mod_cast hr's', ?_⟩
    intro n pattern
    let extend (i : ℕ) : Bool := if h : i < n then pattern ⟨i, h⟩ else false
    obtain ⟨y, hy⟩ := hall extend
    let U (i : Fin n) : Set Y :=
      if pattern i then {z | f i z < (r' : ℝ)} else {z | (s' : ℝ) < f i z}
    have hopen : IsOpen (⋂ i, U i) := by
      apply isOpen_iInter_of_finite
      intro i
      cases h : pattern i
      · simpa [U, h] using isOpen_lt (f := fun _ : Y => (s' : ℝ)) continuous_const (hf i)
      · simpa [U, h] using isOpen_lt (g := fun _ : Y => (r' : ℝ)) (hf i) continuous_const
    have hyU : y ∈ ⋂ i, U i := by
      refine Set.mem_iInter.mpr fun i => ?_
      have hiy := hy i
      have hext : extend i = pattern i := dif_pos i.isLt
      rw [hext] at hiy
      cases h : pattern i
      · have hlo : s ≤ f i y := by simpa [h] using hiy
        simpa [U, h] using hs's.trans_le hlo
      · have hhi : f i y ≤ r := by simpa [h] using hiy
        simpa [U, h] using hhi.trans_lt hrr'
    obtain ⟨x, hx⟩ := he.exists_mem_open hopen ⟨y, hyU⟩
    refine ⟨x, fun i => ?_⟩
    have hix := Set.mem_iInter.mp hx i
    cases h : pattern i
    · have hlo : (s' : ℝ) < f i (e x) := by simpa [U, h] using hix
      simpa [h] using hlo.le
    · have hhi : f i (e x) < (r' : ℝ) := by simpa [U, h] using hix
      simpa [h] using hhi.le
  · rintro ⟨r, s, hrs, hall⟩
    refine ⟨r, s, by exact_mod_cast hrs, ?_⟩
    intro pattern
    let K (i : ℕ) : Set Y :=
      {y | if pattern i then f i y ≤ (r : ℝ) else (s : ℝ) ≤ f i y}
    have hclosed (i : ℕ) : IsClosed (K i) := by
      cases h : pattern i
      · simpa [K, h] using isClosed_le (f := fun _ : Y => (s : ℝ)) continuous_const (hf i)
      · simpa [K, h] using isClosed_le (g := fun _ : Y => (r : ℝ)) (hf i) continuous_const
    have hfinite (indices : Finset ℕ) : (Set.univ ∩ ⋂ i ∈ indices, K i).Nonempty := by
      obtain ⟨x, hx⟩ := hall (indices.sup id + 1) (fun i => pattern i)
      refine ⟨e x, Set.mem_univ _, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
      have hiLt : i < indices.sup id + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      exact hx ⟨i, hiLt⟩
    obtain ⟨y, hy⟩ := isCompact_univ.inter_iInter_nonempty K hclosed hfinite
    exact ⟨y, fun i => Set.mem_iInter.mp hy.2 i⟩

/-- Successively deciding coordinates of a proposed independent sequence name gives
an independent sequence already in the ground space. -/
private theorem not_forcesFailure {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (A : Set C(X, ℝ)) (hNIP : NIP A) (P : Type v) [Preorder P] [Nonempty P] :
    ¬ ForcesFailure P A := by
  classical
  rintro ⟨name, r, s, hrs, hforced⟩
  let next (p : P) (n : ℕ) : P := Classical.choose (name.dense p n)
  have hnext (p : P) (n : ℕ) :
      next p n ≤ p ∧ ∃ a, name.value (next p n) n a :=
    Classical.choose_spec (name.dense p n)
  let conditions : ℕ → P :=
    Nat.rec (Classical.choice inferInstance) (fun n p => next p n)
  have hdescending : Antitone conditions :=
    antitone_nat_of_succ_le fun n => (hnext (conditions n) n).1
  let f (n : ℕ) : A := Classical.choose (hnext (conditions n) n).2
  have hf (n : ℕ) : name.value (conditions (n + 1)) n (f n) :=
    Classical.choose_spec (hnext (conditions n) n).2
  have hfinite (n : ℕ) : Shatters (fun (i : Fin n) x => (f i : C(X, ℝ)) x) r s :=
    hforced (conditions n) n (fun i => f i) fun (i : Fin n) =>
      name.persistent (hdescending (Nat.succ_le_of_lt i.isLt)) (hf i)
  have hdense : DenseRange (id : X → X) := Function.surjective_id.denseRange
  obtain ⟨a, b, hab, hshatters⟩ :=
    (shatters_iff_finite id hdense (fun i x => (f i : C(X, ℝ)) x)
      (fun i => (f i : C(X, ℝ)).continuous)).mpr ⟨r, s, hrs, hfinite⟩
  exact hNIP a b hab f hshatters

/-- Collapse forcing by finite initial segments of the desired enumeration. -/
private abbrev collapseOrder (A : Type u) : Preorder (ULift.{w} (List A)) where
  le q p := ∃ tail : List A, q.down = p.down ++ tail
  le_refl p := ⟨[], by simp⟩
  le_trans := by
    rintro p q r ⟨t, ht⟩ ⟨s, hs⟩
    exact ⟨s ++ t, by rw [ht, hs, List.append_assoc]⟩

private theorem collapse_name (A : Type u) (a₀ : A) :
    @Collapses (ULift.{w} (List A)) (collapseOrder A) A := by
  let order : Preorder (ULift.{w} (List A)) := collapseOrder A
  let name : SequenceName (ULift.{w} (List A)) A :=
    { value := fun p n a => p.down[n]? = some a
      unique := fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)
      persistent := by
        rintro p q n a ⟨tail, hq⟩ hp
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hp
        rw [hq, List.getElem?_append_left hi, hp]
      dense := by
        intro p n
        let tail := List.replicate (n + 1) a₀
        let q : ULift.{w} (List A) := ⟨p.down ++ tail⟩
        have hn : n < q.down.length := by
          change n < (p.down ++ tail).length
          simp only [List.length_append, List.length_replicate, tail]
          omega
        exact ⟨q, ⟨tail, rfl⟩, q.down[n], List.getElem?_eq_some_iff.mpr ⟨hn, rfl⟩⟩ }
  refine ⟨name, fun p a => ?_⟩
  exact ⟨⟨p.down ++ [a]⟩, ⟨[a], rfl⟩, p.down.length, List.getElem?_concat_length⟩

end OMA.S_mo_371827

open OMA.S_mo_371827 in
theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  classical
  constructor
  · rintro ⟨X, hTop, hCompact, _, A, _, _, hNIP, P, hOrder, hNonempty, _, hfailed⟩
    exact @not_forcesFailure X hTop hCompact A hNIP P hOrder hNonempty hfailed
  · intro X _ _ _ A _ huncountable hNIP
    have hnonempty : Nonempty A := by
      by_contra h
      exact huncountable ⟨⟨fun _ => 0, fun a _ _ => (h ⟨a⟩).elim⟩⟩
    let P := ULift (List A)
    let order : Preorder P := collapseOrder A
    refine ⟨P, inferInstance, ⟨⟨[]⟩⟩, collapse_name A (Classical.choice hnonempty), ?_⟩
    intro p
    have hnonemptyCone : Nonempty (Set.Iic p) := ⟨⟨p, Set.mem_Iic.mpr (le_refl p)⟩⟩
    exact not_forcesFailure A hNIP (Set.Iic p)
