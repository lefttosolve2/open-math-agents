import FormalConjectures.ErdosProblems.«596»

/-! Erdős–Hajnal countable edge coloring of arbitrary C₄-free graphs.
Credit: @JaviSoto. -/

section
open Cardinal Set SimpleGraph
open scoped Cardinal

private def iter {W : Type} (op : W → W → W) (U : Set W) : ℕ → Set W
  | 0 => U
  | n + 1 => iter op U n ∪ range fun p : iter op U n × iter op U n => op p.1 p.2

private lemma split_set {W : Type} (op : W → W → W) (S : Set W) (hS : ℵ₀ < #S) :
    ∃ (I : Type) (_ : LinearOrder I) (rank : W → I),
      (∀ i, #(S ∩ {x | rank x = i} : Set W) < #S) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, op x y = z → ¬ (rank x < rank z ∧ rank y < rank z)) := by
  classical
  let cl (U : Set W) : Set W := ⋃ n, iter op U n
  have step (U : Set W) : Monotone (iter op U) := monotone_nat_of_le_succ fun _ => subset_union_left
  have cl_mono : Monotone cl := fun U V hUV => iUnion_mono fun n => by
    induction n with
    | zero => exact hUV
    | succ n ih => exact union_subset_union ih fun _ ⟨⟨x, y⟩, h⟩ => ⟨(⟨x, ih x.2⟩, ⟨y, ih y.2⟩), h⟩
  have cl_closed {U : Set W} {x y : W} (hx : x ∈ cl U) (hy : y ∈ cl U) : op x y ∈ cl U := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨max i j + 1, .inr ⟨(⟨x, step U (le_max_left i j) hi⟩, ⟨y, step U (le_max_right i j) hj⟩), rfl⟩⟩
  have cl_small (U : Set W) : #(cl U) ≤ max ℵ₀ #U := by
    let k := max ℵ₀ #U
    have hk : ℵ₀ ≤ k := le_max_left _ _
    have h (n : ℕ) : #(iter op U n) ≤ k := by
      induction n with
      | zero => exact le_max_right _ _
      | succ n ih =>
        refine (mk_union_le _ _).trans <| (add_le_add ih ?_).trans_eq (add_eq_self hk)
        refine mk_range_le.trans ?_; rw [mk_prod]; simpa using (mul_le_mul' ih ih).trans_eq (mul_eq_self hk)
    exact (mk_iUnion_le _).trans <| by rw [mk_nat]; exact (mul_le_mul' hk (ciSup_le h)).trans_eq (mul_eq_self hk)
  let I := (ord #S).ToType
  have hi : #I = #S := by simp [I]
  let e : I ≃ S := (Cardinal.eq.mp hi).some
  have : Nonempty S := by by_contra! h; simp at hS
  have : Nonempty I := Nonempty.map e.symm ‹Nonempty S›
  let U (i : I) : Set W := (fun j : I => (e j : W)) '' Iic i
  let F (i : I) := cl (U i)
  have fm : Monotone F := cl_mono.comp fun _ _ hij => image_mono (Iic_subset_Iic.mpr hij)
  have exs (x : S) : ({i | x.1 ∈ F i} : Set I).Nonempty :=
    ⟨e.symm x, mem_iUnion.mpr ⟨0, e.symm x, mem_Iic.mpr le_rfl, by simp⟩⟩
  let r (x : S) := (wellFounded_lt (α := I)).min _ (exs x)
  have hr (x : S) : x.1 ∈ F (r x) := (wellFounded_lt (α := I)).min_mem {i | x.1 ∈ F i} (exs x)
  have least (x : S) (i : I) (hx : x.1 ∈ F i) : r x ≤ i :=
    le_of_not_gt ((wellFounded_lt (α := I)).not_lt_min {i | x.1 ∈ F i} hx)
  let rank (x : W) : I := if h : x ∈ S then r ⟨x, h⟩ else Classical.choice ‹Nonempty I›
  have rmem {x : W} (hx : x ∈ S) : x ∈ F (rank x) := by simpa [rank, hx] using hr ⟨x, hx⟩
  have rle {x : W} (hx : x ∈ S) {i : I} (hi : x ∈ F i) : rank x ≤ i := by simpa [rank, hx] using least ⟨x, hx⟩ i hi
  refine ⟨I, inferInstance, rank, fun i => ?_, fun x hx y hy z hz hop ⟨h1, h2⟩ => ?_⟩
  · have sub : S ∩ {x | rank x = i} ⊆ F i := fun x hx => (show rank x = i from hx.2) ▸ rmem hx.1
    refine (mk_le_mk_of_subset sub).trans_lt <| (cl_small (U i)).trans_lt <| max_lt hS <| mk_image_le.trans_lt ?_
    simpa only [hi] using mk_Iic_lt i (by simp [I]) (hi ▸ hS.le)
  · exact (max_lt h1 h2).not_ge (rle hz (hop ▸ cl_closed (fm (le_max_left _ _) (rmem hx)) (fm (le_max_right _ _) (rmem hy))))

private def Colored {W : Type} (G : SimpleGraph W) (S : Set W) : Prop :=
  ∃ c : W → W → ℕ, (∀ x y, c x y = c y x) ∧
    ∀ f : Fin 6 ↪ W, (∀ i, f i ∈ S) → (∀ i, G.Adj (f i) (f (i + 1))) →
      ∀ j, ¬ (∀ i, c (f i) (f (i + 1)) = j)

private theorem colored_all {W : Type} (G : SimpleGraph W) (hG : (cycleGraph 4).Free G) (S : Set W) :
    Colored G S := by
  classical
  let op (x y : W) : W := if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else x
  have hop {x y z : W} (hne : x ≠ y) (hx : G.Adj x z) (hy : G.Adj y z) : op x y = z := by
    have h : ∃ z, G.Adj x z ∧ G.Adj y z := ⟨z, hx, hy⟩
    rw [show op x y = h.choose by simp [op, h]]
    by_contra huv
    let f : Fin 4 → W := ![x, h.choose, y, z]
    have h1 := h.choose_spec.1; have h2 := h.choose_spec.2
    have hf : Function.Injective f := fun i j => by
      have := h1.ne; have := h2.ne; have := hx.ne; have := hy.ne
      fin_cases i <;> fin_cases j <;> simp [f] <;> grind
    refine hG ⟨⟨⟨f, fun {i j} hij => ?_⟩, hf⟩⟩
    fin_cases i <;> fin_cases j <;> first
      | exact h1 | exact h1.symm | exact h2 | exact h2.symm
      | exact hx | exact hx.symm | exact hy | exact hy.symm
      | exact (by decide : ¬ _) hij | contradiction
  generalize hsize : #S = k
  induction k using WellFoundedLT.induction generalizing S with
  | ind k ih =>
    subst k
    by_cases h : #S ≤ ℵ₀
    · have : Countable S := mk_le_aleph0_iff.mp h
      obtain ⟨label, inj⟩ := Countable.exists_injective_nat S
      let l (x : W) : ℕ := if hx : x ∈ S then label ⟨x, hx⟩ else 0
      refine ⟨fun x y => min (l x) (l y), fun _ _ => min_comm _ _, fun f hf _ j hc => ?_⟩
      have hj : min (l (f 0)) (l (f 1)) = min (l (f 2)) (l (f 3)) := (hc 0).trans (hc 2).symm
      have disj (i k : Fin 6) (hik : i ≠ k) : l (f i) ≠ l (f k) := fun h' =>
        hik (f.injective (congrArg Subtype.val (inj (by simpa [l, hf i, hf k] using h'))))
      have := disj 0 2 (by decide); have := disj 0 3 (by decide)
      have := disj 1 2 (by decide); have := disj 1 3 (by decide); omega
    obtain ⟨I, inst, r, small, order⟩ := split_set op S (lt_of_not_ge h)
    let _ := inst
    choose c symm good using fun i => ih _ (small i) _ rfl
    let d (x y : W) := if r x = r y then c (r x) x y + 1 else 0
    refine ⟨d, fun x y => by by_cases he : r x = r y <;> simp [d, he, Ne.symm, symm], fun f hf adj j hj => ?_⟩
    cases j with
    | zero =>
      have diff (i : Fin 6) : r (f i) ≠ r (f (i + 1)) := fun h => by simpa [d, h] using hj i
      obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 6 => r (f i)) (by simp)
      have hp : i - 1 + 1 = i := sub_add_cancel ..
      exact order _ (hf (i - 1)) _ (hf (i + 1)) _ (hf i)
        (hop (fun h => (show ∀ k : Fin 6, k - 1 ≠ k + 1 by decide) i (f.injective h))
          (by simpa only [hp] using adj (i - 1)) (adj i).symm)
        ⟨lt_of_le_of_ne (hmax _ (by simp)) (by simpa only [hp] using diff (i - 1)),
         lt_of_le_of_ne (hmax _ (by simp)) (diff i).symm⟩
    | succ j =>
      have same (i : Fin 6) : r (f i) = r (f (i + 1)) := by by_contra h; simpa [d, h] using hj i
      have hsame (i : Fin 6) : r (f i) = r (f 0) := by
        have := same 0; have := same 1; have := same 2; have := same 3; have := same 4
        fin_cases i <;> grind
      exact good (r (f 0)) f (fun i => ⟨hf i, hsame i⟩) adj j fun i => by
        simpa only [d, if_pos (same i), Nat.add_right_cancel_iff, hsame i] using hj i

theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.C4_free_countable_escape := by
  intro W G hG
  obtain ⟨c, cs, good⟩ := colored_all G hG univ
  let d (j : ℕ) : SimpleGraph W :=
    { Adj x y := G.Adj x y ∧ c x y = j
      symm := ⟨fun x y h => ⟨h.1.symm, (cs y x).trans h.2⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  refine ⟨d, ⟨by ext x y; simp [iSup_adj, d], fun i j hij => disjoint_iff_inf_le.mpr fun _ _ h =>
    (hij (h.1.2.symm.trans h.2.2)).elim⟩, fun j ⟨f⟩ => ?_⟩
  have hedge (i : Fin 6) : (d j).Adj (f i) (f (i + 1)) :=
    f.toHom.map_adj ((by decide : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1)) i)
  exact good f.toEmbedding (fun _ => mem_univ _) (fun i => (hedge i).1) j fun i => (hedge i).2

end
