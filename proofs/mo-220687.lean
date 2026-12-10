import OMAStatements.S_mo_220687

/-!
# Proof of MO 220687 ("Nicely" strong measure zero sets)

Source: https://mathoverflow.net/questions/220687

Summary of proof:
1. (`HasContinuousModulus e X → X.Countable`) Fix `M : ℕ`. For a continuous modulus `F`,
   each `f ↦ e.symm (F f n)` is locally constant on Baire space `ℕ → ℕ`. Using a finite
   coloring lemma on Laver trees (`laver_finite_coloring`), we perform level-by-level fusion
   to construct a Laver tree `T ⊆ List ℕ` such that at every node `σ` of length `n` and child
   `σ ++ [m] ∈ T`, all branches `f ∈ [T]` extending `σ ++ [m]` send `I_n(f) ∩ [-M, M]` into a
   single bin of width `2 * 2 ^ (-m)` (or empty). By Bolzano-Weierstrass on `[-M - 1, M + 1]`,
   each node `σ ∈ T` yields a single accumulation point `c_σ` such that every `x ∈ [-M, M]`
   with `x ≠ c_σ` can avoid the bin for some child `m`. Thus every `x ∈ [-M, M] \ {c_σ : σ ∈ T}`
   admits an avoiding branch `f ∈ [T]`, so `X ∩ [-M, M] ⊆ {c_σ : σ ∈ T}` is countable. Taking
   the countable union over `M : ℕ` shows `X` is countable.
2. (`X.Countable → HasContinuousModulus e X`) Enumerate `X = {g n}` (or use `0` if empty) and
   cover `g n` by a rational open interval of width `2 ^ (-f n)` depending only on `f n`.
3. (`CH → ∃ X, IsStrongMeasureZero X ∧ ¬ HasContinuousModulus e X`) Under `#ℝ = ℵ₁`, well-order
   all dense open sets in order type `ω₁` and construct a Luzin set `X` by transfinite recursion
   using the Baire Category Theorem. Then `X` is uncountable (hence has no continuous modulus
   by (1)) and strong measure zero (cover a dense rational set with even indices and the
   countable remainder with odd indices).
-/

namespace OMA_MO220687

open OMA.S_mo_220687

/-! ### Section 1: Finite prefixes and local constancy on Baire space `ℕ → ℕ` -/

private def prefixOf (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => prefixOf f k ++ [f k]

private lemma prefixOf_length (f : ℕ → ℕ) (k : ℕ) : (prefixOf f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixOf, ih]

private lemma prefixOf_eq_iff (f g : ℕ → ℕ) (k : ℕ) :
    prefixOf f k = prefixOf g k ↔ ∀ i < k, f i = g i := by
  induction k with
  | zero => simp [prefixOf]
  | succ k ih =>
    simp only [prefixOf]
    constructor
    · intro h
      have hlen : (prefixOf f k).length = (prefixOf g k).length := by
        rw [prefixOf_length, prefixOf_length]
      have hsplit := List.append_inj h hlen
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact ih.mp hsplit.1 i hi'
      · exact List.singleton_inj.mp hsplit.2
    · intro h
      have h1 : prefixOf f k = prefixOf g k := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 : f k = g k := h k (Nat.lt_succ_self k)
      rw [h1, h2]

private lemma prefixOf_prefix_of_le (f : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    prefixOf f j <+: prefixOf f k := by
  induction hjk with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma prefixOf_take (f : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (prefixOf f k).take j = prefixOf f j := by
  obtain ⟨t, ht⟩ := prefixOf_prefix_of_le f hjk
  rw [← ht, List.take_left' (prefixOf_length f j)]

private lemma continuous_baire_local_const {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h : (ℕ → ℕ) → α} (hh : Continuous h) (f : ℕ → ℕ) :
    ∃ k : ℕ, ∀ g : ℕ → ℕ, prefixOf g k = prefixOf f k → h g = h f := by
  have hopen : IsOpen (h ⁻¹' {h f}) := (isOpen_discrete {h f}).preimage hh
  have hmem : h ⁻¹' {h f} ∈ nhds f := hopen.mem_nhds rfl
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, t, ht, hsub⟩ := hmem
  refine ⟨I.sup id + 1, fun g hg => ?_⟩
  have hfg := (prefixOf_eq_iff g f (I.sup id + 1)).mp hg
  have hgmem : g ∈ Set.pi (I : Set ℕ) t := by
    intro i hi
    have hilt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [hfg i hilt]
    exact mem_of_mem_nhds (ht i)
  exact hsub hgmem

/-! ### Section 2: Laver trees, finite coloring lemma, and fusion -/

private def IsLaverTree (T : Set (List ℕ)) (τ : List ℕ) : Prop :=
  τ ∈ T ∧ (∀ ρ ∈ T, τ <+: ρ) ∧ ∀ ρ ∈ T, {m : ℕ | ρ ++ [m] ∈ T}.Infinite

private def Branch (T : Set (List ℕ)) (τ : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, τ.length ≤ k → prefixOf f k ∈ T

private lemma branch_prefix_eq {T : Set (List ℕ)} {τ : List ℕ} {f : ℕ → ℕ}
    (hT : IsLaverTree T τ) (hf : Branch T τ f) :
    prefixOf f τ.length = τ := by
  have hmem : prefixOf f τ.length ∈ T := hf τ.length le_rfl
  have hpre : τ <+: prefixOf f τ.length := hT.2.1 _ hmem
  obtain ⟨t, ht⟩ := hpre
  have hlen : (τ ++ t).length = τ.length := by rw [ht, prefixOf_length]
  rw [List.length_append] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ht0, List.append_nil] at ht
  exact ht.symm

private lemma restrictTree_isLaver {T : Set (List ℕ)} {τ ρ : List ℕ}
    (hT : IsLaverTree T τ) (hρ : ρ ∈ T) :
    IsLaverTree {η ∈ T | ρ <+: η} ρ := by
  refine ⟨⟨hρ, List.prefix_refl ρ⟩, fun η hη => hη.2, fun η hη => ?_⟩
  have hinf := hT.2.2 η hη.1
  exact hinf.mono (fun m hm => ⟨hm, hη.2.trans (List.prefix_append η [m])⟩)

private lemma laver_glue {T : Set (List ℕ)} {ρ : List ℕ} {α : Type*}
    {c : (ℕ → ℕ) → α} {j : α} {A : Set ℕ} (hA : A.Infinite)
    (hρ : ρ ∈ T) (S : ℕ → Set (List ℕ))
    (hS_sub : ∀ m ∈ A, S m ⊆ T)
    (hS_lav : ∀ m ∈ A, IsLaverTree (S m) (ρ ++ [m]))
    (hS_col : ∀ m ∈ A, ∀ f, Branch (S m) (ρ ++ [m]) f → c f = j) :
    ∃ S' : Set (List ℕ), S' ⊆ T ∧ IsLaverTree S' ρ ∧ ∀ f, Branch S' ρ f → c f = j := by
  let S' : Set (List ℕ) := {ρ} ∪ ⋃ m ∈ A, S m
  have hsub : S' ⊆ T := by
    rintro η (hη | hη)
    · rw [Set.mem_singleton_iff.mp hη]; exact hρ
    · simp only [Set.mem_iUnion] at hη
      obtain ⟨m, hm, hηm⟩ := hη
      exact hS_sub m hm hηm
  have hlav : IsLaverTree S' ρ := by
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · rintro η (hη | hη)
      · rw [Set.mem_singleton_iff.mp hη]
      · simp only [Set.mem_iUnion] at hη
        obtain ⟨m, hm, hηm⟩ := hη
        exact (List.prefix_append ρ [m]).trans ((hS_lav m hm).2.1 η hηm)
    · rintro η (hη | hη)
      · rw [Set.mem_singleton_iff.mp hη]
        refine hA.mono (fun m hm => Or.inr ?_)
        simp only [Set.mem_iUnion]
        exact ⟨m, hm, (hS_lav m hm).1⟩
      · simp only [Set.mem_iUnion] at hη
        obtain ⟨m, hm, hηm⟩ := hη
        refine ((hS_lav m hm).2.2 η hηm).mono (fun i hi => Or.inr ?_)
        simp only [Set.mem_iUnion]
        exact ⟨m, hm, hi⟩
  refine ⟨S', hsub, hlav, fun f hf => ?_⟩
  have hpre0 : prefixOf f ρ.length = ρ := branch_prefix_eq hlav hf
  have h1 : prefixOf f (ρ.length + 1) ∈ S' := hf (ρ.length + 1) (Nat.le_succ _)
  have hne : prefixOf f (ρ.length + 1) ≠ ρ := by
    intro heq
    have := congrArg List.length heq
    rw [prefixOf_length] at this
    omega
  have h1' : prefixOf f (ρ.length + 1) ∈ ⋃ m ∈ A, S m := by
    rcases h1 with h1 | h1
    · exact (hne h1).elim
    · exact h1
  simp only [Set.mem_iUnion] at h1'
  obtain ⟨m, hm, hmem1⟩ := h1'
  have hm_eq : m = f ρ.length := by
    have hpre_m : ρ ++ [m] <+: prefixOf f (ρ.length + 1) := (hS_lav m hm).2.1 _ hmem1
    rw [prefixOf, hpre0] at hpre_m
    obtain ⟨t, ht⟩ := hpre_m
    have hlen : (ρ ++ [m] ++ t).length = (ρ ++ [f ρ.length]).length := congrArg List.length ht
    simp at hlen
    rw [hlen, List.append_nil] at ht
    exact List.singleton_inj.mp (List.append_cancel_left ht)
  subst hm_eq
  refine hS_col (f ρ.length) hm f (fun k hk => ?_)
  have hk' : ρ.length + 1 ≤ k := by simpa using hk
  have hfk : prefixOf f k ∈ S' := hf k (Nat.le_trans (Nat.le_succ _) hk')
  have hnek : prefixOf f k ≠ ρ := by
    intro heq
    have := congrArg List.length heq
    rw [prefixOf_length] at this
    omega
  rcases hfk with hfk | hfk
  · exact (hnek hfk).elim
  · simp only [Set.mem_iUnion] at hfk
    obtain ⟨m', hm', hmemk⟩ := hfk
    have hpre_m' : ρ ++ [m'] <+: prefixOf f k := (hS_lav m' hm').2.1 _ hmemk
    have htake : (prefixOf f k).take (ρ.length + 1) = ρ ++ [m'] := by
      obtain ⟨t, ht⟩ := hpre_m'
      rw [← ht, List.take_left' (by simp)]
    rw [prefixOf_take f hk', prefixOf, hpre0] at htake
    have hm'_eq : m' = f ρ.length :=
      (List.singleton_inj.mp (List.append_cancel_left htake)).symm
    rwa [← hm'_eq]

private lemma laver_finite_coloring {r : ℕ} {T : Set (List ℕ)} {τ : List ℕ}
    (hT : IsLaverTree T τ) {c : (ℕ → ℕ) → Fin r} (hc : Continuous c) :
    ∃ (j : Fin r) (S : Set (List ℕ)),
      S ⊆ T ∧ IsLaverTree S τ ∧ ∀ f, Branch S τ f → c f = j := by
  let W : Fin r → Set (List ℕ) := fun j =>
    {ρ ∈ T | ∃ S : Set (List ℕ), S ⊆ T ∧ IsLaverTree S ρ ∧ ∀ f, Branch S ρ f → c f = j}
  by_contra hcontra
  have hτ_not : ∀ j : Fin r, τ ∉ W j :=
    fun j ⟨_, S, hsub, hlav, hcol⟩ => hcontra ⟨j, S, hsub, hlav, hcol⟩
  have hstep : ∀ ρ ∈ T, (∀ j : Fin r, ρ ∉ W j) →
      ∃ m : ℕ, ρ ++ [m] ∈ T ∧ ∀ j : Fin r, ρ ++ [m] ∉ W j := by
    intro ρ hρ hρ_not
    by_contra hno
    have hcover : {m : ℕ | ρ ++ [m] ∈ T} ⊆ ⋃ j : Fin r, {m : ℕ | ρ ++ [m] ∈ W j} := by
      intro m hm
      by_contra hnot
      exact hno ⟨m, hm, fun j hj => hnot (Set.mem_iUnion.mpr ⟨j, hj⟩)⟩
    have hinf : (⋃ j : Fin r, {m : ℕ | ρ ++ [m] ∈ W j}).Infinite :=
      (hT.2.2 ρ hρ).mono hcover
    have hex : ∃ j : Fin r, {m : ℕ | ρ ++ [m] ∈ W j}.Infinite := by
      by_contra hall
      have hfin : (⋃ j : Fin r, {m : ℕ | ρ ++ [m] ∈ W j}).Finite :=
        Set.finite_iUnion (fun j => Set.not_infinite.mp (fun hj => hall ⟨j, hj⟩))
      exact hinf hfin
    obtain ⟨j, hj_inf⟩ := hex
    let A := {m : ℕ | ρ ++ [m] ∈ W j}
    have hchoose : ∀ m : ℕ, m ∈ A →
        ∃ S : Set (List ℕ), S ⊆ T ∧ IsLaverTree S (ρ ++ [m]) ∧
          ∀ f, Branch S (ρ ++ [m]) f → c f = j := fun m hm => hm.2
    classical
    let Sfun : ℕ → Set (List ℕ) := fun m =>
      if hm : m ∈ A then Classical.choose (hchoose m hm) else ∅
    have hglued := laver_glue (c := c) (j := j) hj_inf hρ Sfun
      (fun m hm => by change (if h : m ∈ A then _ else ∅) ⊆ T; rw [dif_pos hm]
                      exact (Classical.choose_spec (hchoose m hm)).1)
      (fun m hm => by change IsLaverTree (if h : m ∈ A then _ else ∅) (ρ ++ [m]); rw [dif_pos hm]
                      exact (Classical.choose_spec (hchoose m hm)).2.1)
      (fun m hm => by change ∀ f, Branch (if h : m ∈ A then _ else ∅) (ρ ++ [m]) f → c f = j
                      rw [dif_pos hm]; exact (Classical.choose_spec (hchoose m hm)).2.2)
    exact hρ_not j ⟨hρ, hglued⟩
  -- Build an infinite branch avoiding all `W j`
  let Good : Type := {ρ : List ℕ // ρ ∈ T ∧ ∀ j : Fin r, ρ ∉ W j}
  let nextGood : Good → Good := fun g =>
    ⟨g.1 ++ [Classical.choose (hstep g.1 g.2.1 g.2.2)],
      (Classical.choose_spec (hstep g.1 g.2.1 g.2.2)).1,
      (Classical.choose_spec (hstep g.1 g.2.1 g.2.2)).2⟩
  let seq : ℕ → Good := fun k => Nat.rec ⟨τ, hT.1, hτ_not⟩ (fun _ cur => nextGood cur) k
  have hseq_len : ∀ k, (seq k).1.length = τ.length + k := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      show (nextGood (seq k)).1.length = τ.length + (k + 1)
      simp only [nextGood, List.length_append, List.length_singleton, ih]
      omega
  have hseq_step : ∀ k, (seq (k + 1)).1 =
      (seq k).1 ++ [Classical.choose (hstep (seq k).1 (seq k).2.1 (seq k).2.2)] :=
    fun _ => rfl
  let f : ℕ → ℕ := fun i =>
    if i < τ.length then τ.getD i 0
    else Classical.choose (hstep (seq (i - τ.length)).1 (seq (i - τ.length)).2.1
      (seq (i - τ.length)).2.2)
  have hf_tau : prefixOf f τ.length = τ := by
    have haux : ∀ j ≤ τ.length, prefixOf f j = τ.take j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [prefixOf, ih (Nat.le_of_succ_le hj)]
        have hjlt : j < τ.length := hj
        have hfj : f j = τ[j] := by
          simp only [f, if_pos hjlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
          rfl
        rw [hfj, List.take_succ_eq_append_getElem hjlt]
    simpa [List.take_length] using haux τ.length le_rfl
  have hf_seq : ∀ k, prefixOf f (τ.length + k) = (seq k).1 := by
    intro k
    induction k with
    | zero => simpa [seq] using hf_tau
    | succ k ih =>
      have h1 : τ.length + (k + 1) = (τ.length + k) + 1 := by omega
      rw [h1, prefixOf, ih, hseq_step]
      have hnotlt : ¬ (τ.length + k < τ.length) := by omega
      simp only [f, if_neg hnotlt, Nat.add_sub_cancel_left]
  obtain ⟨L, hL⟩ := continuous_baire_local_const hc f
  let k0 := L
  let ρ := (seq k0).1
  have hρ_eq : prefixOf f (τ.length + k0) = ρ := hf_seq k0
  let S := {η ∈ T | ρ <+: η}
  have hS_lav : IsLaverTree S ρ := restrictTree_isLaver hT (seq k0).2.1
  have hρ_in_W : ρ ∈ W (c f) := by
    refine ⟨(seq k0).2.1, S, fun _ h => h.1, hS_lav, fun g hg => ?_⟩
    have hg_pre : prefixOf g ρ.length = ρ := branch_prefix_eq hS_lav hg
    rw [hseq_len k0] at hg_pre
    have hLle : L ≤ τ.length + k0 := Nat.le_add_left L τ.length
    have hgL : prefixOf g L = prefixOf f L := by
      rw [← prefixOf_take g hLle, hg_pre, ← hρ_eq, prefixOf_take f hLle]
    exact hL g hgL
  exact (seq k0).2.2 (c f) hρ_in_W

/-! ### Section 3: Bin coloring of rational intervals and Laver fusion -/

private def numBins (M m : ℕ) : ℕ := (2 * M + 1) * 2 ^ m + 1

private lemma binColor_aux_nonneg {M m : ℕ} {a : ℝ} (h : -(M : ℝ) - 1 ≤ a) :
    (0 : ℝ) ≤ (a + (M : ℝ) + 1) * (2 : ℝ) ^ m :=
  mul_nonneg (by linarith) (by positivity)

private lemma binColor_aux_lt {M m : ℕ} {a : ℝ} (h : -(M : ℝ) - 1 ≤ a ∧ a < (M : ℝ)) :
    ⌊(a + (M : ℝ) + 1) * (2 : ℝ) ^ m⌋₊ < (2 * M + 1) * 2 ^ m := by
  have h1 : (a + (M : ℝ) + 1) * (2 : ℝ) ^ m < ((2 * M + 1) * 2 ^ m : ℕ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlt : a + (M : ℝ) + 1 < (2 * M + 1 : ℕ) := by push_cast; linarith [h.2]
    have := mul_lt_mul_of_pos_right hlt hpos
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  exact (Nat.floor_lt (binColor_aux_nonneg h.1)).mpr h1

private noncomputable def binColor (M m : ℕ) (I : RatInterval) : Fin (numBins M m) :=
  let a : ℝ := (I.1.1 : ℝ)
  if h : -(M : ℝ) - 1 ≤ a ∧ a < (M : ℝ) then
    ⟨⌊(a + (M : ℝ) + 1) * (2 : ℝ) ^ m⌋₊ + 1, Nat.succ_lt_succ (binColor_aux_lt h)⟩
  else
    ⟨0, Nat.succ_pos _⟩

private noncomputable def binCenter (M m j : ℕ) : ℝ :=
  -(M : ℝ) - 1 + ((j : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ))

private lemma binColor_zero_disjoint {M m : ℕ} {I : RatInterval}
    (hw : I.width = (2 : ℝ) ^ (-(m : ℤ)))
    (hc : (binColor M m I).1 = 0) {x : ℝ} (hx : x ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) :
    x ∉ I.toSet := by
  intro hmem
  have h1 : (I.1.1 : ℝ) < x := hmem.1
  have h2 : x < (I.1.2 : ℝ) := hmem.2
  have h3 : (I.1.2 : ℝ) = (I.1.1 : ℝ) + (2 : ℝ) ^ (-(m : ℤ)) := by
    unfold RatInterval.width at hw; linarith
  have hpow : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hcond : -(M : ℝ) - 1 ≤ (I.1.1 : ℝ) ∧ (I.1.1 : ℝ) < (M : ℝ) := by
    constructor <;> linarith [hx.1, hx.2]
  simp only [binColor, dif_pos hcond] at hc
  exact Nat.succ_ne_zero _ hc

private lemma binColor_pos_bound {M m : ℕ} {I : RatInterval}
    (hw : I.width = (2 : ℝ) ^ (-(m : ℤ)))
    (hpos : 0 < (binColor M m I).1) :
    binCenter M m ((binColor M m I).1 - 1) ∈ Set.Icc (-(M : ℝ) - 1) ((M : ℝ) + 1) ∧
    ∀ y ∈ I.toSet, |y - binCenter M m ((binColor M m I).1 - 1)| < (2 : ℝ) ^ (-(m : ℤ)) := by
  by_cases hcond : -(M : ℝ) - 1 ≤ (I.1.1 : ℝ) ∧ (I.1.1 : ℝ) < (M : ℝ)
  · simp only [binColor, dif_pos hcond] at hpos ⊢
    set j := ⌊((I.1.1 : ℝ) + (M : ℝ) + 1) * (2 : ℝ) ^ m⌋₊
    have hnonneg : (0 : ℝ) ≤ ((I.1.1 : ℝ) + (M : ℝ) + 1) * (2 : ℝ) ^ m := by
      have : (0 : ℝ) ≤ (I.1.1 : ℝ) + (M : ℝ) + 1 := by linarith [hcond.1]
      positivity
    have hj_le : (j : ℝ) ≤ ((I.1.1 : ℝ) + (M : ℝ) + 1) * (2 : ℝ) ^ m := Nat.floor_le hnonneg
    have hj_lt : ((I.1.1 : ℝ) + (M : ℝ) + 1) * (2 : ℝ) ^ m < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpinv : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have ha_lo : -(M : ℝ) - 1 + (j : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ (I.1.1 : ℝ) := by
      rw [hpinv]
      have := (mul_inv_le_iff₀ hp).mpr hj_le
      linarith
    have ha_hi : (I.1.1 : ℝ) < -(M : ℝ) - 1 + ((j : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [hpinv]
      have := (lt_mul_inv_iff₀ hp).mpr hj_lt
      linarith
    have hpow_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
      rw [hpinv]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    constructor
    · simp only [Nat.add_sub_cancel, Set.mem_Icc, binCenter]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
      constructor
      · nlinarith
      · linarith [ha_lo, hcond.2, hpow_le]
    · intro y hy
      simp only [Nat.add_sub_cancel, binCenter]
      have h3 : (I.1.2 : ℝ) = (I.1.1 : ℝ) + (2 : ℝ) ^ (-(m : ℤ)) := by
        unfold RatInterval.width at hw; linarith
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2, ha_lo, ha_hi, h3]
  · simp only [binColor, dif_neg hcond] at hpos
    exact (Nat.lt_irrefl 0 hpos).elim

private lemma fusion_laver_tree {e : RatInterval ≃ ℕ} {F : (ℕ → ℕ) → (ℕ → ℕ)}
    (hF : Continuous F) (M : ℕ) :
    ∃ (T : Set (List ℕ)) (col : List ℕ → (m : ℕ) → Fin (numBins M m)),
      IsLaverTree T [] ∧
      ∀ f, Branch T [] f → ∀ n : ℕ,
        binColor M (f n) (e.symm (F f n)) = col (prefixOf f n) (f n) := by
  classical
  -- Total shrink function with NO dependent proof arguments on `τ`
  let shrinkRes : ∀ (n : ℕ) (Tn : Set (List ℕ)), IsLaverTree Tn [] →
      (τ : List ℕ) → Fin (numBins M (τ.getD n 0)) × Set (List ℕ) :=
    fun n Tn hTn τ =>
      if hτ : τ ∈ Tn then
        let m := τ.getD n 0
        let c : (ℕ → ℕ) → Fin (numBins M m) := fun f => binColor M m (e.symm (F f n))
        have hc : Continuous c :=
          (continuous_of_discreteTopology (f := fun k => binColor M m (e.symm k))).comp
            ((continuous_apply n).comp hF)
        let hex := laver_finite_coloring (restrictTree_isLaver hTn hτ) hc
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
      else
        (⟨0, Nat.succ_pos _⟩, ∅)
  have hshrink_spec : ∀ (n : ℕ) (Tn : Set (List ℕ)) (hTn : IsLaverTree Tn []) (τ : List ℕ)
      (hτ : τ ∈ Tn),
      (shrinkRes n Tn hTn τ).2 ⊆ Tn ∧
      IsLaverTree (shrinkRes n Tn hTn τ).2 τ ∧
      ∀ f, Branch (shrinkRes n Tn hTn τ).2 τ f →
        binColor M (τ.getD n 0) (e.symm (F f n)) = (shrinkRes n Tn hTn τ).1 := by
    intro n Tn hTn τ hτ
    dsimp only [shrinkRes]
    rw [dif_pos hτ]
    set m := τ.getD n 0
    set c : (ℕ → ℕ) → Fin (numBins M m) := fun f => binColor M m (e.symm (F f n))
    have hc : Continuous c :=
      (continuous_of_discreteTopology (f := fun k => binColor M m (e.symm k))).comp
        ((continuous_apply n).comp hF)
    set hex := laver_finite_coloring (restrictTree_isLaver hTn hτ) hc
    have hsp := Classical.choose_spec (Classical.choose_spec hex)
    exact ⟨hsp.1.trans (fun _ h => h.1), hsp.2.1, hsp.2.2⟩
  -- Build the nested sequence `seq n : { T // IsLaverTree T [] }`
  let stepTree : ∀ n : ℕ, { Tn : Set (List ℕ) // IsLaverTree Tn [] } →
      { Tn1 : Set (List ℕ) // IsLaverTree Tn1 [] } := fun n ⟨Tn, hTn⟩ =>
    let Tn1 : Set (List ℕ) :=
      { η ∈ Tn | η.length ≤ n + 1 ∨ η ∈ (shrinkRes n Tn hTn (η.take (n + 1))).2 }
    ⟨Tn1, by
      refine ⟨⟨hTn.1, Or.inl (by simp)⟩, fun _ _ => List.nil_prefix, fun ρ hρ => ?_⟩
      by_cases hle : ρ.length ≤ n
      · refine (hTn.2.2 ρ hρ.1).mono (fun i hi => ⟨hi, Or.inl ?_⟩)
        simp only [List.length_append, List.length_singleton]; omega
      · have hge : n + 1 ≤ ρ.length := by omega
        set τ := ρ.take (n + 1)
        have hτ_mem : τ ∈ Tn := by
          rcases hρ.2 with hle1 | hmem
          · have htake_eq : τ = ρ := List.take_of_length_le hle1
            rw [htake_eq]; exact hρ.1
          · by_contra hnot
            dsimp only [shrinkRes] at hmem
            rw [dif_neg hnot] at hmem
            exact hmem
        have hsp := hshrink_spec n Tn hTn τ hτ_mem
        have hρ_in_S : ρ ∈ (shrinkRes n Tn hTn τ).2 := by
          rcases hρ.2 with hle1 | hmem
          · have htake_eq : τ = ρ := List.take_of_length_le hle1
            rw [← htake_eq]; exact hsp.2.1.1
          · exact hmem
        refine (hsp.2.1.2.2 ρ hρ_in_S).mono (fun i hi => ?_)
        refine ⟨hsp.1 hi, Or.inr ?_⟩
        have htake_eq : (ρ ++ [i]).take (n + 1) = τ := List.take_append_of_le_length hge
        rw [htake_eq]; exact hi⟩
  let seq : ℕ → { Tn : Set (List ℕ) // IsLaverTree Tn [] } :=
    fun n => Nat.rec ⟨Set.univ, Set.mem_univ _, fun _ _ => List.nil_prefix,
      fun _ _ => Set.infinite_univ⟩ stepTree n
  have hmono : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 := fun n _ h => h.1
  have hmono_le : ∀ {a b}, a ≤ b → (seq b).1 ⊆ (seq a).1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hmono _).trans ih
  have hstab : ∀ n η, η.length ≤ n + 1 → (η ∈ (seq (n + 1)).1 ↔ η ∈ (seq n).1) := by
    intro n η hlen
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hlen⟩⟩
  have hstab_ge : ∀ {a b} η, η.length ≤ a → a ≤ b → (η ∈ (seq b).1 ↔ η ∈ (seq a).1) := by
    intro a b η hlen hab
    induction hab with
    | refl => rfl
    | @step k hak ih =>
      have hk1 : η.length ≤ k + 1 := le_trans hlen (le_trans hak (Nat.le_succ k))
      rw [hstab k η hk1, ih]
  let Tstar : Set (List ℕ) := ⋂ n : ℕ, (seq n).1
  have hmem_Tstar : ∀ η, η ∈ Tstar ↔ η ∈ (seq η.length).1 := by
    intro η
    constructor
    · intro h; exact Set.mem_iInter.mp h η.length
    · intro h
      refine Set.mem_iInter.mpr (fun n => ?_)
      rcases le_total n η.length with hle | hle
      · exact hmono_le hle h
      · exact (hstab_ge η le_rfl hle).mpr h
  have hTstar_lav : IsLaverTree Tstar [] := by
    refine ⟨(hmem_Tstar []).mpr (seq 0).2.1, fun _ _ => List.nil_prefix, fun ρ hρ => ?_⟩
    have hρ' : ρ ∈ (seq ρ.length).1 := (hmem_Tstar ρ).mp hρ
    refine ((seq ρ.length).2.2.2 ρ hρ').mono (fun m hm => ?_)
    show ρ ++ [m] ∈ Tstar
    rw [hmem_Tstar]
    have hlen : (ρ ++ [m]).length = ρ.length + 1 := by simp
    rw [hlen]
    exact (hstab ρ.length (ρ ++ [m]) (by simp)).mpr hm
  let col : List ℕ → (m : ℕ) → Fin (numBins M m) := fun σ m =>
    let τ := σ ++ [m]
    have hget : τ.getD σ.length 0 = m := by
      simp [τ, List.getD_eq_getElem?_getD]
    hget ▸ (shrinkRes σ.length (seq σ.length).1 (seq σ.length).2 τ).1
  refine ⟨Tstar, col, hTstar_lav, fun f hf n => ?_⟩
  set σ := prefixOf f n
  set m := f n
  set τ := σ ++ [m]
  have hτ_eq : prefixOf f (n + 1) = τ := rfl
  have hσ_len : σ.length = n := prefixOf_length f n
  have hτ_in_Tstar : τ ∈ Tstar := by rw [← hτ_eq]; exact hf (n + 1) (Nat.zero_le _)
  have hτ_in_seq : τ ∈ (seq σ.length).1 := by
    rw [hσ_len]
    exact Set.mem_iInter.mp hτ_in_Tstar n
  have hsp := hshrink_spec σ.length (seq σ.length).1 (seq σ.length).2 τ hτ_in_seq
  have hbr : Branch (shrinkRes σ.length (seq σ.length).1 (seq σ.length).2 τ).2 τ f := by
    intro k hk
    have hfk_star : prefixOf f k ∈ Tstar := hf k (Nat.zero_le _)
    have hfk_next : prefixOf f k ∈ (seq (σ.length + 1)).1 :=
      Set.mem_iInter.mp hfk_star (σ.length + 1)
    have hlen_k : σ.length + 1 ≤ k := by simpa [τ] using hk
    rcases hfk_next.2 with hle1 | hmem'
    · have hk_eq : k = σ.length + 1 := by
        rw [prefixOf_length] at hle1; omega
      have hpfk : prefixOf f k = τ := by rw [hk_eq, hσ_len, hτ_eq]
      rw [hpfk]; exact hsp.2.1.1
    · have htake_eq : (prefixOf f k).take (σ.length + 1) = τ := by
        rw [hσ_len, prefixOf_take f (by omega), hτ_eq]
      rw [htake_eq] at hmem'
      exact hmem'
  have hcol_eq := hsp.2.2 f hbr
  have hget : τ.getD σ.length 0 = m := by simp [τ, List.getD_eq_getElem?_getD]
  show binColor M m (e.symm (F f n)) =
    hget ▸ (shrinkRes σ.length (seq σ.length).1 (seq σ.length).2 τ).1
  have h1 : ∀ (n' : ℕ) (hn : σ.length = n') (m' : ℕ) (hm : τ.getD σ.length 0 = m'),
      binColor M m' (e.symm (F f n')) =
        hm ▸ (shrinkRes σ.length (seq σ.length).1 (seq σ.length).2 τ).1 := by
    intro n' hn m' hm
    subst hn; subst hm
    exact hcol_eq
  exact h1 n hσ_len m hget

/-! ### Section 4: Bolzano-Weierstrass on each node implies countability -/

private lemma node_avoiding_point (M : ℕ) {T : Set (List ℕ)}
    (col : List ℕ → (m : ℕ) → Fin (numBins M m))
    (hT : IsLaverTree T []) (σ : List ℕ) (hσ : σ ∈ T) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc (-(M : ℝ)) (M : ℝ), x ≠ c →
      ∃ m : ℕ, σ ++ [m] ∈ T ∧
        ((col σ m).1 = 0 ∨ (2 : ℝ) ^ (-(m : ℤ)) ≤ |x - binCenter M m ((col σ m).1 - 1)|) := by
  let A : Set ℕ := {m : ℕ | σ ++ [m] ∈ T}
  let A0 : Set ℕ := {m ∈ A | (col σ m).1 = 0}
  let A1 : Set ℕ := {m ∈ A | 0 < (col σ m).1}
  have hAinf : A.Infinite := hT.2.2 σ hσ
  by_cases h0 : A0.Infinite
  · refine ⟨0, fun x _ _ => ?_⟩
    obtain ⟨m, hm⟩ := h0.nonempty
    exact ⟨m, hm.1, Or.inl hm.2⟩
  · have h1 : A1.Infinite := by
      have hcov : A ⊆ A0 ∪ A1 := by
        intro m hm
        rcases Nat.eq_zero_or_pos (col σ m).1 with h | h
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr ⟨hm, h⟩
      by_contra h1f
      exact hAinf (((Set.not_infinite.mp h0).union (Set.not_infinite.mp h1f)).subset hcov)
    let mseq : ℕ → ℕ := Nat.nth (· ∈ A1)
    have hmseq_mem : ∀ i, mseq i ∈ A1 := fun i => Nat.nth_mem_of_infinite h1 i
    have hmseq_mono : StrictMono mseq := Nat.nth_strictMono h1
    have hmseq_ge : ∀ i, i ≤ mseq i := hmseq_mono.id_le
    let centers : ℕ → ℝ := fun i => binCenter M (mseq i) ((col σ (mseq i)).1 - 1)
    have hcenters_mem : ∀ i, centers i ∈ Set.Icc (-(M : ℝ) - 1) ((M : ℝ) + 1) := by
      intro i
      have hpos : 0 < (col σ (mseq i)).1 := (hmseq_mem i).2
      have hlt : (col σ (mseq i)).1 < numBins M (mseq i) := (col σ (mseq i)).2
      simp only [centers, binCenter, Set.mem_Icc]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(mseq i : ℤ)) := by positivity
      have hpow_inv : (2 : ℝ) ^ (-(mseq i : ℤ)) = ((2 : ℝ) ^ (mseq i))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      constructor
      · nlinarith
      · have hle_nat : (col σ (mseq i)).1 - 1 + 1 ≤ (2 * M + 1) * 2 ^ (mseq i) := by
          unfold numBins at hlt; omega
        have hle_real : (((col σ (mseq i)).1 - 1 : ℕ) : ℝ) + 1 ≤
            ((2 * M + 1 : ℝ) * (2 : ℝ) ^ (mseq i)) := by
          exact_mod_cast hle_nat
        have hmul : ((((col σ (mseq i)).1 - 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (-(mseq i : ℤ)) ≤
            2 * (M : ℝ) + 1 := by
          rw [hpow_inv]
          have hp : (0 : ℝ) < (2 : ℝ) ^ (mseq i) := by positivity
          exact (mul_inv_le_iff₀ hp).mpr hle_real
        linarith
    obtain ⟨c, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hcenters_mem
    refine ⟨c, fun x _ hxc => ?_⟩
    set δ : ℝ := |x - c|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hxc)
    rw [Metric.tendsto_atTop] at hφ_tend
    obtain ⟨N1, hN1⟩ := hφ_tend (δ / 2) (half_pos hδ)
    have hpow_tend : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at hpow_tend
    obtain ⟨N2, hN2⟩ := hpow_tend (δ / 2) (half_pos hδ)
    let i := max N1 N2
    have hdist1 : |centers (φ i) - c| < δ / 2 := by
      simpa [Real.dist_eq] using hN1 i (le_max_left N1 N2)
    have hi_le : N2 ≤ mseq (φ i) :=
      le_trans (le_max_right N1 N2) (le_trans (hφ_mono.id_le i) (hmseq_ge (φ i)))
    have hpow_lt : (2 : ℝ) ^ (-(mseq (φ i) : ℤ)) < δ / 2 := by
      have h2 := hN2 (mseq (φ i)) hi_le
      simp only [Real.dist_eq, sub_zero,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ mseq (φ i))] at h2
      have heq : (2 : ℝ) ^ (-(mseq (φ i) : ℤ)) = (1 / 2 : ℝ) ^ (mseq (φ i)) := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rwa [heq]
    refine ⟨mseq (φ i), (hmseq_mem (φ i)).1, Or.inr ?_⟩
    have htri : δ ≤ |x - centers (φ i)| + |centers (φ i) - c| := by
      have := abs_add_le (x - centers (φ i)) (centers (φ i) - c)
      simpa [δ, sub_add_sub_cancel] using this
    linarith

lemma hasContinuousModulus_implies_countable (e : RatInterval ≃ ℕ) (X : Set ℝ)
    (h : HasContinuousModulus e X) : X.Countable := by
  obtain ⟨F, hF, hmod⟩ := h
  have hwidth : ∀ f n, (e.symm (F f n)).width = (2 : ℝ) ^ (-(f n : ℤ)) :=
    fun f n => (hmod f).2 n
  have hbound : ∀ M : ℕ, (X ∩ Set.Icc (-(M : ℝ)) (M : ℝ)).Countable := by
    intro M
    obtain ⟨T, col, hT, hT_col⟩ := fusion_laver_tree hF M
    classical
    let cPt : List ℕ → ℝ := fun σ =>
      if hσ : σ ∈ T then Classical.choose (node_avoiding_point M col hT σ hσ) else 0
    have hsub : X ∩ Set.Icc (-(M : ℝ)) (M : ℝ) ⊆ Set.range cPt := by
      intro x ⟨hxX, hxIcc⟩
      by_contra hxnot
      have hstep : ∀ σ ∈ T, ∃ m : ℕ, σ ++ [m] ∈ T ∧
          ((col σ m).1 = 0 ∨
            (2 : ℝ) ^ (-(m : ℤ)) ≤ |x - binCenter M m ((col σ m).1 - 1)|) := by
        intro σ hσ
        have hne : x ≠ cPt σ := fun heq => hxnot ⟨σ, heq.symm⟩
        simp only [cPt, dif_pos hσ] at hne
        exact Classical.choose_spec (node_avoiding_point M col hT σ hσ) x hxIcc hne
      let Node := {σ : List ℕ // σ ∈ T}
      let nextNode : Node → Node := fun g =>
        ⟨g.1 ++ [Classical.choose (hstep g.1 g.2)], (Classical.choose_spec (hstep g.1 g.2)).1⟩
      let seq : ℕ → Node := fun k => Nat.rec ⟨[], hT.1⟩ (fun _ cur => nextNode cur) k
      let f : ℕ → ℕ := fun k => Classical.choose (hstep (seq k).1 (seq k).2)
      have hf_eq : ∀ k, prefixOf f k = (seq k).1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [prefixOf, ih]
      have hbr : Branch T [] f := fun k _ => by rw [hf_eq k]; exact (seq k).2
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp ((hmod f).1 hxX)
      have hcol_eq : binColor M (f n) (e.symm (F f n)) = col (prefixOf f n) (f n) :=
        hT_col f hbr n
      have hspec : (col (seq n).1 (f n)).1 = 0 ∨
          (2 : ℝ) ^ (-(f n : ℤ)) ≤ |x - binCenter M (f n) ((col (seq n).1 (f n)).1 - 1)| :=
        (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2
      rw [← hf_eq n] at hspec
      rcases hspec with hzero | hge
      · rw [← hcol_eq] at hzero
        exact binColor_zero_disjoint (hwidth f n) hzero hxIcc hxn
      · by_cases hz : (col (prefixOf f n) (f n)).1 = 0
        · rw [← hcol_eq] at hz
          exact binColor_zero_disjoint (hwidth f n) hz hxIcc hxn
        · have hpos : 0 < (binColor M (f n) (e.symm (F f n))).1 := by
            rw [hcol_eq]; omega
          have hlt := (binColor_pos_bound (hwidth f n) hpos).2 x hxn
          rw [hcol_eq] at hlt
          linarith
    exact (Set.countable_range cPt).mono hsub
  have hcov : X = ⋃ M : ℕ, X ∩ Set.Icc (-(M : ℝ)) (M : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hx
      obtain ⟨M, hM⟩ := exists_nat_ge |x|
      exact ⟨M, hx, neg_le_of_abs_le hM, le_of_abs_le hM⟩
    · rintro ⟨_, hx, _⟩; exact hx
  rw [hcov]
  exact Set.countable_iUnion hbound

/-! ### Section 5: Countable sets have a continuous modulus -/

private lemma sub_two_zpow_lt (x : ℝ) (m : ℕ) : x - (2 : ℝ) ^ (-(m : ℤ)) < x := by
  have : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  linarith

private lemma lt_add_inv_two_pow (q : ℚ) (m : ℕ) : q < q + (2 : ℚ)⁻¹ ^ m := by
  have : (0 : ℚ) < (2 : ℚ)⁻¹ ^ m := by positivity
  linarith

private noncomputable def coverPoint (x : ℝ) (m : ℕ) : RatInterval :=
  let q : ℚ := Classical.choose (exists_rat_btwn (sub_two_zpow_lt x m))
  ⟨(q, q + (2 : ℚ)⁻¹ ^ m), lt_add_inv_two_pow q m⟩

private lemma coverPoint_mem (x : ℝ) (m : ℕ) : x ∈ (coverPoint x m).toSet := by
  have hlt : x - (2 : ℝ) ^ (-(m : ℤ)) < x := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    linarith
  have hspec := Classical.choose_spec (exists_rat_btwn hlt)
  simp only [coverPoint, RatInterval.toSet, Set.mem_Ioo]
  refine ⟨hspec.2, ?_⟩
  push_cast
  have heq : ((2 : ℝ)⁻¹) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  linarith [hspec.1, heq]

private lemma coverPoint_width (x : ℝ) (m : ℕ) :
    (coverPoint x m).width = (2 : ℝ) ^ (-(m : ℤ)) := by
  have h1 : (coverPoint x m).width = ((2 : ℝ)⁻¹) ^ m := by
    simp only [coverPoint, RatInterval.width]
    push_cast
    ring
  rw [h1, zpow_neg, zpow_natCast, inv_pow]

lemma countable_implies_hasContinuousModulus (e : RatInterval ≃ ℕ) (X : Set ℝ)
    (hX : X.Countable) : HasContinuousModulus e X := by
  by_cases hne : X.Nonempty
  · obtain ⟨g, hg⟩ := hX.exists_eq_range hne
    let F : (ℕ → ℕ) → (ℕ → ℕ) := fun f n => e (coverPoint (g n) (f n))
    have hcont : Continuous F :=
      continuous_pi fun n =>
        (continuous_of_discreteTopology (f := fun k => e (coverPoint (g n) k))).comp
          (continuous_apply n)
    refine ⟨F, hcont, fun f => ⟨?_, fun n => ?_⟩⟩
    · intro x hx
      rw [hg] at hx
      obtain ⟨n, rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨n, by simpa [F] using coverPoint_mem (g n) (f n)⟩
    · simpa [F] using coverPoint_width (g n) (f n)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    let F : (ℕ → ℕ) → (ℕ → ℕ) := fun f n => e (coverPoint 0 (f n))
    have hcont : Continuous F :=
      continuous_pi fun n =>
        (continuous_of_discreteTopology (f := fun k => e (coverPoint 0 k))).comp
          (continuous_apply n)
    refine ⟨F, hcont, fun f => ⟨Set.empty_subset _, fun n => ?_⟩⟩
    simpa [F] using coverPoint_width 0 (f n)

/-! ### Section 6: Under CH, a Luzin set is SMZ and has no continuous modulus -/

private lemma denseOpen_card_le_continuum :
    Cardinal.mk { U : Set ℝ // IsOpen U ∧ Dense U } ≤ Cardinal.continuum := by
  let φ : { U : Set ℝ // IsOpen U ∧ Dense U } → Set RatInterval :=
    fun U => { I : RatInterval | I.toSet ⊆ U.1 }
  have hinj : Function.Injective φ := by
    intro U V hUV
    apply Subtype.ext
    ext x
    constructor <;> intro hx
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.2.1 x hx
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      have hab : a < b := by exact_mod_cast (ha2.trans hb1)
      let I : RatInterval := ⟨(a, b), hab⟩
      have hIU : I ∈ φ U := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2, ha1, hb2]
      rw [hUV] at hIU
      exact hIU ⟨ha2, hb1⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.2.1 x hx
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      have hab : a < b := by exact_mod_cast (ha2.trans hb1)
      let I : RatInterval := ⟨(a, b), hab⟩
      have hIV : I ∈ φ V := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2, ha1, hb2]
      rw [← hUV] at hIV
      exact hIV ⟨ha2, hb1⟩
  calc
    Cardinal.mk { U : Set ℝ // IsOpen U ∧ Dense U }
        ≤ Cardinal.mk (Set RatInterval) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk RatInterval := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left (by norm_num)
        (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

private lemma dense_compl_singleton_real (p : ℝ) : Dense ({p}ᶜ : Set ℝ) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨y, hy⟩ := hWne
  by_cases hyEq : y = p
  · subst hyEq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW y hy
    refine ⟨y + ε / 2, hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hε), half_lt_self hε]
    · simp; linarith
  · exact ⟨y, hy, hyEq⟩

lemma exists_luzin_of_ch (hCH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ X : Set ℝ, ¬ X.Countable ∧ ∀ U : Set ℝ, IsOpen U → Dense U → (X \ U).Countable := by
  let ι : Type := (Cardinal.aleph.{0} 1).out
  have hmk_ι : Cardinal.mk ι = Cardinal.aleph.{0} 1 := Cardinal.mk_out (Cardinal.aleph.{0} 1)
  obtain ⟨r, hr_wo, hord⟩ := Cardinal.exists_ord_eq ι
  have : IsWellOrder ι r := hr_wo
  have hle : Cardinal.mk { U : Set ℝ // IsOpen U ∧ Dense U } ≤ Cardinal.mk ι := by
    calc
      Cardinal.mk { U : Set ℝ // IsOpen U ∧ Dense U } ≤ Cardinal.continuum :=
        denseOpen_card_le_continuum
      _ = Cardinal.mk ℝ := Cardinal.mk_real.symm
      _ = Cardinal.aleph.{0} 1 := hCH
      _ = Cardinal.mk ι := hmk_ι.symm
  have : Nonempty { U : Set ℝ // IsOpen U ∧ Dense U } :=
    ⟨⟨Set.univ, isOpen_univ, dense_univ⟩⟩
  obtain ⟨inj⟩ : Nonempty ({ U : Set ℝ // IsOpen U ∧ Dense U } ↪ ι) := hle
  let Uenum : ι → { U : Set ℝ // IsOpen U ∧ Dense U } := Function.invFun inj
  have hUsurj : Function.Surjective Uenum :=
    (Function.leftInverse_invFun inj.injective).surjective
  -- Every initial segment `{ β : ι // r β α }` is countable
  have hseg_cnt : ∀ α : ι, Countable { β : ι // r β α } := by
    intro α
    rw [← Cardinal.mk_le_aleph0_iff]
    have hlt : ((Ordinal.typein r) α).card < Cardinal.aleph 1 := by
      rw [← hmk_ι]
      exact Cardinal.card_typein_lt α hord
    have hle0 : ((Ordinal.typein r) α).card ≤ Cardinal.aleph0 := by
      have hsucc : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
        rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
      rw [← hsucc] at hlt
      exact Order.le_of_lt_succ hlt
    have hcard_seg : Cardinal.mk { β : ι // r β α } = ((Ordinal.typein r) α).card := by
      have hwo : IsWellOrder (Subtype { β : ι | r β α }) (Subrel r { β : ι | r β α }) :=
        (Subrel.relEmbedding r { β : ι | r β α }).isWellOrder
      exact (@Ordinal.card_type _ (Subrel r { β : ι | r β α }) hwo).symm
    rw [hcard_seg]
    exact hle0
  -- Transfinite recursion along the well-order `r` on `ι`
  let choosePt : ∀ α : ι, (∀ β : ι, r β α → ℝ) → ℝ := fun α prev =>
    have : Countable { β : ι // r β α } := hseg_cnt α
    have hdense : Dense (⋂ β : { β : ι // r β α },
        (Uenum β.1).1 ∩ ({prev β.1 β.2}ᶜ : Set ℝ)) :=
      dense_iInter_of_isOpen (fun β => (Uenum β.1).2.1.inter isOpen_compl_singleton)
        (fun β => (Uenum β.1).2.2.inter_of_isOpen_left
          (dense_compl_singleton_real (prev β.1 β.2)) (Uenum β.1).2.1)
    Classical.choose hdense.nonempty
  let xFn : ι → ℝ := hr_wo.wf.fix choosePt
  have hxFn_spec : ∀ α β : ι, r β α → xFn α ∈ (Uenum β).1 ∧ xFn α ≠ xFn β := by
    intro α β hβα
    have hfix : xFn α = choosePt α (fun γ _ => xFn γ) := hr_wo.wf.fix_eq choosePt α
    have : Countable { γ : ι // r γ α } := hseg_cnt α
    have hdense : Dense (⋂ γ : { γ : ι // r γ α }, (Uenum γ.1).1 ∩ ({xFn γ.1}ᶜ : Set ℝ)) :=
      dense_iInter_of_isOpen (fun γ => (Uenum γ.1).2.1.inter isOpen_compl_singleton)
        (fun γ => (Uenum γ.1).2.2.inter_of_isOpen_left
          (dense_compl_singleton_real (xFn γ.1)) (Uenum γ.1).2.1)
    have hmem : xFn α ∈ ⋂ γ : { γ : ι // r γ α }, (Uenum γ.1).1 ∩ ({xFn γ.1}ᶜ : Set ℝ) := by
      rw [hfix]
      exact Classical.choose_spec hdense.nonempty
    have hmemβ := Set.mem_iInter.mp hmem ⟨β, hβα⟩
    exact ⟨hmemβ.1, hmemβ.2⟩
  have hxFn_inj : Function.Injective xFn := by
    intro α β hab
    rcases trichotomous_of r α β with hlt | heq | hgt
    · exact ((hxFn_spec β α hlt).2 hab.symm).elim
    · exact heq
    · exact ((hxFn_spec α β hgt).2 hab).elim
  refine ⟨Set.range xFn, ?_, ?_⟩
  · intro hcnt
    have hle0 : Cardinal.mk (Set.range xFn) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt.to_subtype
    have heq : Cardinal.mk (Set.range xFn) = Cardinal.aleph 1 := by
      rw [Cardinal.mk_range_eq xFn hxFn_inj, hmk_ι]
    rw [heq] at hle0
    have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
    exact not_lt_of_ge hle0 hlt
  · intro U hUopen hUdense
    obtain ⟨β0, hβ0⟩ := hUsurj ⟨U, hUopen, hUdense⟩
    have hsub : Set.range xFn \ U ⊆ xFn '' ({ α : ι | r α β0 } ∪ {β0}) := by
      rintro _ ⟨⟨α, rfl⟩, hnotU⟩
      refine ⟨α, ?_, rfl⟩
      rcases trichotomous_of r α β0 with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · have hmem : xFn α ∈ (Uenum β0).1 := (hxFn_spec α β0 hgt).1
        rw [hβ0] at hmem
        exact (hnotU hmem).elim
    have hS1 : ({ α : ι | r α β0 } : Set ι).Countable := hseg_cnt β0
    have hcnt_u : ({ α : ι | r α β0 } ∪ {β0} : Set ι).Countable :=
      hS1.union (Set.countable_singleton β0)
    exact (hcnt_u.image xFn).mono hsub

lemma luzin_isStrongMeasureZero {X : Set ℝ}
    (hL : ∀ U : Set ℝ, IsOpen U → Dense U → (X \ U).Countable) :
    IsStrongMeasureZero X := by
  intro f
  obtain ⟨qEnum, hqSurj⟩ := exists_surjective_nat ℚ
  let Ieven : ℕ → RatInterval := fun k => coverPoint (qEnum k : ℝ) (f (2 * k))
  let U : Set ℝ := ⋃ k : ℕ, (Ieven k).toSet
  have hUopen : IsOpen U := isOpen_iUnion fun k => isOpen_Ioo
  have hUdense : Dense U := by
    refine Dense.mono ?_ Rat.denseRange_cast
    rintro _ ⟨q, rfl⟩
    obtain ⟨k, rfl⟩ := hqSurj q
    exact Set.mem_iUnion.mpr ⟨k, coverPoint_mem (qEnum k : ℝ) (f (2 * k))⟩
  have hdiff_cnt : (X \ U).Countable := hL U hUopen hUdense
  by_cases hne : (X \ U).Nonempty
  · obtain ⟨g, hg⟩ := hdiff_cnt.exists_eq_range hne
    let I : ℕ → RatInterval := fun n =>
      if n % 2 = 0 then Ieven (n / 2)
      else coverPoint (g (n / 2)) (f n)
    refine ⟨I, ?_, fun n => ?_⟩
    · intro x hx
      by_cases hxU : x ∈ U
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
        refine Set.mem_iUnion.mpr ⟨2 * k, ?_⟩
        simpa [I] using hk
      · have hxd : x ∈ X \ U := ⟨hx, hxU⟩
        rw [hg] at hxd
        obtain ⟨k, rfl⟩ := hxd
        refine Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
        have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [I, if_neg hodd, hdiv]
        exact coverPoint_mem (g k) (f (2 * k + 1))
    · by_cases hev : n % 2 = 0
      · have h2 : 2 * (n / 2) = n := by omega
        simp only [I, if_pos hev, Ieven, h2]
        exact coverPoint_width (qEnum (n / 2) : ℝ) (f n)
      · simp only [I, if_neg hev]
        exact coverPoint_width (g (n / 2)) (f n)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    let I : ℕ → RatInterval := fun n =>
      if n % 2 = 0 then Ieven (n / 2) else coverPoint 0 (f n)
    refine ⟨I, ?_, fun n => ?_⟩
    · intro x hx
      have hxU : x ∈ U := by
        by_contra hnot
        have : x ∈ X \ U := ⟨hx, hnot⟩
        rw [hne] at this
        exact this
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
      refine Set.mem_iUnion.mpr ⟨2 * k, ?_⟩
      simpa [I] using hk
    · by_cases hev : n % 2 = 0
      · have h2 : 2 * (n / 2) = n := by omega
        simp only [I, if_pos hev, Ieven, h2]
        exact coverPoint_width (qEnum (n / 2) : ℝ) (f n)
      · simp only [I, if_neg hev]
        exact coverPoint_width 0 (f n)

end OMA_MO220687

theorem OMA.solution : type_of% @OMA.S_mo_220687.main := by
  refine ⟨fun e X => ⟨OMA_MO220687.hasContinuousModulus_implies_countable e X,
    OMA_MO220687.countable_implies_hasContinuousModulus e X⟩, fun hCH e => ?_⟩
  obtain ⟨X, huncnt, hL⟩ := OMA_MO220687.exists_luzin_of_ch hCH
  exact ⟨X, OMA_MO220687.luzin_isStrongMeasureZero hL, fun hmod =>
    huncnt (OMA_MO220687.hasContinuousModulus_implies_countable e X hmod)⟩
